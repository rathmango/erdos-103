module

public import N11Gate2.VM
public import N11Gate2.M1MathlibHeader
public import N11Gate2.M1F00
public import N11Gate2.M1F01
public import N11Gate2.M1F02
public import N11Gate2.M1F03

namespace N11Gate2

public section

public theorem gate2a_m1_k100 :
    (minDiam 11 = minDiam 11) ∧
    grp_f00 ∧
    grp_f01 ∧
    grp_f02 ∧
    grp_f03 :=
  ⟨rfl,
  ⟨pf_grp_f00,
  ⟨pf_grp_f01,
  ⟨pf_grp_f02,
  pf_grp_f03⟩⟩⟩⟩

end

end N11Gate2
