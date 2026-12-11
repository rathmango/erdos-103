module

public import N101213CoreVM.Body

/-!
# `N101213CoreVM.Table`: the core table and the closure test (ISA sections 6.5, 8.4)

* `CoreTree`: the cores of `cores.bin` in file order, as a binary tree whose nodes store the
  number of cores of their left subtree; `CoreTree.get t id` is core number `id` (`none` iff
  `id ≥` number of cores, when the stored sizes are right: `treeSized`).
* `TreeRefuted env t`: every core of the table is refuted (`coreOK`) and the stored sizes are
  right.  Small subtrees are evaluated by the kernel (`treeOK`), the upper part of the tree
  is a proof term, so no kernel theorem has to run more than one group of cores.
* `coreMatch`, `coreClose`: the two tests on a `CTRL/CORE` word `sub = 3, t@5(2), id@7(20),
  mask@27(30)` at a reached child with mask `M` (ISA 6.5).  Sets of pool cells are not bit
  masks in the checker (`N101213VM.Root`): `M = Σ 2^c` is kept only for the equality test
  with the `mask` field, and `g_t(C) ⊆ P ∪ {v}` is tested on the reversed code
  `Σ_{c ∈ P ∪ {v}} 2^(m-1-c)` with the per-cell constants `rbit = 2^(m-1-c)` (`t = 0`) and
  `g_t = 2^(m-1-g_t(c))` of `N101213VM.Cell`: the digit of each image must be `1`.

Invariant for the later soundness proof: a consumed word closes the prefix `P ∪ {v}` because
core `id` is refuted (no admissible configuration has free points in all cells of `C`) and
every cell of `g_t(C)` is a cell of `P ∪ {v}`; with the V4 transport of ISA 6.5 no admissible
configuration extends the prefix.  The equality with the `mask` field only decides *when* a
word is consumed and is not needed for soundness.

No soundness statement is proved here.
-/

namespace N101213CoreVM

open N101213VM

public section

/-! ### The table -/

/-- The cores in file order; `node sz a b` stores `sz` = the number of cores of `a`. -/
public inductive CoreTree where
  | leaf (c : Core) : CoreTree
  | node (sz : Nat) (a b : CoreTree) : CoreTree

/-- Core number `id` of the table (counting the leaves from the left, from `0`). -/
@[expose] public noncomputable def CoreTree.get (t : CoreTree) (id : Nat) : Option Core :=
  @CoreTree.rec (fun _ => Nat → Option Core)
    (fun c id => @Bool.rec (fun _ => Option Core) none (some c) (Nat.beq id (nat_lit 0)))
    (fun sz _ _ iha ihb id =>
      @Bool.rec (fun _ => Option Core) (iha id) (ihb (Nat.sub id sz)) (Nat.ble sz id))
    t id

/-- The number of cores of a table. -/
@[expose] public noncomputable def CoreTree.size (t : CoreTree) : Nat :=
  @CoreTree.rec (fun _ => Nat) (fun _ => nat_lit 1) (fun _ _ _ na nb => Nat.add na nb) t

/-- Every node stores the size of its left subtree. -/
@[expose] public noncomputable def treeSized (t : CoreTree) : Bool :=
  @CoreTree.rec (fun _ => Bool) (fun _ => true)
    (fun sz a _ iha ihb => band (Nat.beq sz a.size) (band iha ihb)) t

/-- Every core of `t` is refuted (ISA 4.10); evaluated left to right. -/
@[expose] public noncomputable def treeCoresOk (env : Env) (t : CoreTree) : Bool :=
  @CoreTree.rec (fun _ => Bool) (fun c => coreOK env c)
    (fun _ _ _ iha ihb => @Bool.rec (fun _ => Bool) false ihb iha) t

/-- The kernel-evaluated test for a small table: sizes right, every core refuted. -/
@[expose] public noncomputable def treeOK (env : Env) (t : CoreTree) : Bool :=
  band (treeSized t) (treeCoresOk env t)

/-- **Every core of the table is refuted**, and the stored sizes are right. -/
public inductive TreeRefuted (env : Env) : CoreTree → Prop where
  | eval (t : CoreTree) (h_ok : treeOK env t = true) : TreeRefuted env t
  | node (sz : Nat) (a b : CoreTree) (h_sz : Nat.beq sz a.size = true)
      (h_a : TreeRefuted env a) (h_b : TreeRefuted env b) : TreeRefuted env (CoreTree.node sz a b)

/-- The per-size data of the core-table root layer: `tm = 2^m` (used for `M` only) and the
cores. -/
public structure CoreTab where
  tm : Nat
  tree : CoreTree

/-! ### The closure test on one word -/

@[expose] public def SH27 : Nat := nat_lit 134217728

/-- The reversed-code bit of the image `g_t(c)` of a cell (`t = 0`: the cell itself). -/
@[expose] public noncomputable def imgSel (t : Nat) : Cell → Nat :=
  @Bool.rec (fun _ => Cell → Nat)
    (@Bool.rec (fun _ => Cell → Nat)
      (@Bool.rec (fun _ => Cell → Nat) (fun c => c.g3) (fun c => c.g2) (Nat.beq t (nat_lit 2)))
      (fun c => c.g1) (Nat.beq t (nat_lit 1)))
    (fun c => c.rbit) (Nat.beq t (nat_lit 0))

/-- `g_t(C) ⊆ P ∪ {v}`: for every cell of the core, the digit of its image in the reversed
code `mrev` of `P ∪ {v}` is `1`. -/
@[expose] public noncomputable def imgIn (sel : Cell → Nat) (mrev : Nat) (cells : List Cell) :
    Bool :=
  @List.rec Cell (fun _ => Bool) true
    (fun c _ ih =>
      @Bool.rec (fun _ => Bool) false ih
        (Nat.beq (Nat.mod (Nat.div mrev (sel c)) (nat_lit 2)) (nat_lit 1)))
    cells

/-- The word `pk` is a `CTRL/CORE` word whose `mask` field equals `M` (ISA 6.5).  `pk = 0`
(no word) never matches. -/
@[expose] public noncomputable def coreMatch (pk M : Nat) : Bool :=
  @Bool.rec (fun _ => Bool) false (Nat.beq (Nat.mod pk (nat_lit 32)) (nat_lit 26))
    (Nat.beq (Nat.div pk SH27) M)

/-- The requirements on a matching word: `id <` number of cores and `g_t(C) ⊆ P ∪ {v}`
(`mrev` = reversed code of `P ∪ {v}`). -/
@[expose] public noncomputable def coreClose (tree : CoreTree) (pk mrev : Nat) : Bool :=
  @Option.rec Core (fun _ => Bool) false
    (fun core =>
      imgIn (imgSel (Nat.mod (Nat.div pk (nat_lit 32)) (nat_lit 4))) mrev core.cells)
    (tree.get (Nat.mod (Nat.div pk (nat_lit 128)) (nat_lit 1048576)))

/-- What the next word does at a reached child. -/
public inductive Hit where
  | miss : Hit
  | bad : Hit
  | closed : Hit

/-- ISA 6.5 at a reached child with mask `M` and reversed code `mrev`: `miss` (nothing is
consumed), `closed` (the word is consumed and the prefix is closed) or `bad` (reject). -/
@[expose] public noncomputable def coreHit (tree : CoreTree) (pk M mrev : Nat) : Hit :=
  @Bool.rec (fun _ => Hit) Hit.miss
    (@Bool.rec (fun _ => Hit) Hit.bad Hit.closed (coreClose tree pk mrev))
    (coreMatch pk M)

end

end N101213CoreVM
