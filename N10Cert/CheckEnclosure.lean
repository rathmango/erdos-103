module

public import N10Cert.Defs

/-!
# `N10Cert`: kernel evaluation of the enclosure chain

`enclosureCheck10_true` — exact rational interval arithmetic on the tight bracket of `z10`
(width `< 10⁻⁶⁰`): the signs `P10' > 0`, `S_M > 0`, the square-root witnesses, and the
inclusion of the frame-0 coordinates of the 8 moving vertices in the certificate's Krawczyk
box (radius `10⁻³⁶`).
-/

@[expose] public section

namespace N10Cert

open N101213Core

theorem enclosureCheck10_true : enclosureCheck10 = true := by decide +kernel

end N10Cert
