module

public import N13Cert.Defs

/-!
# `N13Cert`: kernel evaluation of the enclosure chain

* `enclosureCheck13_true` — exact rational interval arithmetic on the tight bracket of `z13`
  (width `< 10⁻⁶⁰`): the signs `P13' > 0`, `S_M > 0`, the square-root witnesses, and the
  inclusion of the interval enclosure of every candidate point in its dyadic box `C13box i`
  (grid `2⁻²⁰⁰`);
* `frame0Check13_true` — the frame-0 coordinates computed from the dyadic boxes (interval
  width `< 2 · 10⁻⁵⁹`) lie in the reference's frame-0 enclosure `Q_0^sym` (width `> 2 · 10⁻³⁸`)
  for the 11 moving vertices.
-/

@[expose] public section

namespace N13Cert

open N101213Core

theorem enclosureCheck13_true : enclosureCheck13 = true := by decide +kernel

theorem frame0Check13_true : frame0Check13 = true := by decide +kernel

end N13Cert
