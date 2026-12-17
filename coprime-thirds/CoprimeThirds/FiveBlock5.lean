module

public import CoprimeThirds.FiveBase

@[expose] public section
namespace CoprimeThirds.Rank.Five

set_option maxHeartbeats 1000000

lemma case155 : Cert 1 5 5 := by
  intro x y z r s t hx hy hz H
  linarith only [
    hx.before 0 (by decide),
    hx.first,
    hx.second,
    hy.first,
    hz.first,
    (show 8 ≤ 5*x 0 + 5*y 1 + 5*z 4 from H 0 1 4 (by decide)),
    (show 8 ≤ 5*x 0 + 5*y 2 + 5*z 3 from H 0 2 3 (by decide)),
    (show 8 ≤ 5*x 0 + 5*y 3 + 5*z 2 from H 0 3 2 (by decide)),
    (show 8 ≤ 5*x 0 + 5*y 4 + 5*z 1 from H 0 4 1 (by decide)),
    (show 8 ≤ (20*x 1 - 12) + 5*y 4 + 5*z 0 from H 1 4 0 (by decide)),
    (show 8 ≤ (20*x 2 - 12) + 5*y 0 + 5*z 3 from H 2 0 3 (by decide)),
    (show 8 ≤ (20*x 3 - 12) + 5*y 2 + 5*z 0 from H 3 2 0 (by decide)),
    (show 8 ≤ (20*x 4 - 12) + 5*y 0 + 5*z 1 from H 4 0 1 (by decide))]

lemma case222 : Cert 2 2 2 := by
  intro x y z r s t hx hy hz H
  linarith only [
    hx.lo,
    hx.first,
    hy.lo,
    hy.after 2 (by decide),
    hy.hi,
    hy.first,
    hz.lo,
    hz.hi,
    hz.first,
    (show 8 ≤ 5*x 0 + (20*y 4 - 12) + 5*z 1 from H 0 4 1 (by decide)),
    (show 8 ≤ 5*x 1 + 5*y 0 + (20*z 4 - 12) from H 1 0 4 (by decide)),
    (show 8 ≤ 5*x 1 + 5*y 1 + (20*z 3 - 12) from H 1 1 3 (by decide)),
    (show 8 ≤ 5*x 1 + (20*y 3 - 12) + 5*z 1 from H 1 3 1 (by decide)),
    (show 8 ≤ (20*x 2 - 12) + 5*y 1 + (20*z 2 - 12) from H 2 1 2 (by decide)),
    (show 8 ≤ (20*x 3 - 12) + 5*y 1 + 5*z 1 from H 3 1 1 (by decide)),
    (show 8 ≤ (20*x 4 - 12) + 5*y 1 + 5*z 0 from H 4 1 0 (by decide))]

lemma case223 : Cert 2 2 3 := by
  intro x y z r s t hx hy hz H
  linarith only [
    hx.lo,
    hx.first,
    hy.lo,
    hy.first,
    hz.mono (show (0 : Fin 5) ≤ 1 by decide),
    hz.mono (show (1 : Fin 5) ≤ 2 by decide),
    hz.lo,
    hz.first,
    (show 8 ≤ 5*x 0 + 5*y 1 + (20*z 4 - 12) from H 0 1 4 (by decide)),
    (show 8 ≤ 5*x 1 + 5*y 1 + (20*z 3 - 12) from H 1 1 3 (by decide)),
    (show 8 ≤ 5*x 1 + (20*y 2 - 12) + 5*z 2 from H 1 2 2 (by decide)),
    (show 8 ≤ 5*x 1 + (20*y 3 - 12) + 5*z 1 from H 1 3 1 (by decide)),
    (show 8 ≤ 5*x 1 + (20*y 4 - 12) + 5*z 0 from H 1 4 0 (by decide)),
    (show 8 ≤ (20*x 2 - 12) + 5*y 1 + 5*z 2 from H 2 1 2 (by decide)),
    (show 8 ≤ (20*x 3 - 12) + 5*y 1 + 5*z 1 from H 3 1 1 (by decide)),
    (show 8 ≤ (20*x 4 - 12) + 5*y 0 + 5*z 1 from H 4 0 1 (by decide))]

lemma case224 : Cert 2 2 4 := by
  intro x y z r s t hx hy hz H
  linarith only [
    hx.hi,
    hx.first,
    hy.hi,
    hy.first,
    hz.mono (show (0 : Fin 5) ≤ 1 by decide),
    hz.mono (show (1 : Fin 5) ≤ 2 by decide),
    hz.lo,
    hz.first,
    (show 8 ≤ 5*x 0 + (20*y 2 - 12) + 5*z 3 from H 0 2 3 (by decide)),
    (show 8 ≤ 5*x 0 + (20*y 3 - 12) + 5*z 2 from H 0 3 2 (by decide)),
    (show 8 ≤ 5*x 0 + (20*y 4 - 12) + 5*z 1 from H 0 4 1 (by decide)),
    (show 8 ≤ 5*x 1 + 5*y 0 + (20*z 4 - 12) from H 1 0 4 (by decide)),
    (show 8 ≤ 5*x 1 + 5*y 1 + 5*z 3 from H 1 1 3 (by decide)),
    (show 8 ≤ (20*x 2 - 12) + 5*y 1 + 5*z 2 from H 2 1 2 (by decide)),
    (show 8 ≤ (20*x 3 - 12) + 5*y 0 + 5*z 2 from H 3 0 2 (by decide)),
    (show 8 ≤ (20*x 4 - 12) + 5*y 0 + 5*z 1 from H 4 0 1 (by decide))]

lemma case225 : Cert 2 2 5 := by
  intro x y z r s t hx hy hz H
  linarith only [
    hx.first,
    hx.second,
    hy.before 1 (by decide),
    hy.first,
    hz.mono (show (0 : Fin 5) ≤ 1 by decide),
    hz.lo,
    hz.first,
    (show 8 ≤ 5*x 0 + 5*y 1 + 5*z 4 from H 0 1 4 (by decide)),
    (show 8 ≤ 5*x 0 + (20*y 3 - 12) + 5*z 2 from H 0 3 2 (by decide)),
    (show 8 ≤ 5*x 0 + (20*y 4 - 12) + 5*z 1 from H 0 4 1 (by decide)),
    (show 8 ≤ 5*x 1 + 5*y 0 + 5*z 4 from H 1 0 4 (by decide)),
    (show 8 ≤ 5*x 1 + 5*y 1 + 5*z 3 from H 1 1 3 (by decide)),
    (show 8 ≤ 5*x 1 + (20*y 2 - 12) + 5*z 2 from H 1 2 2 (by decide)),
    (show 8 ≤ (20*x 2 - 12) + 5*y 0 + 5*z 3 from H 2 0 3 (by decide)),
    (show 8 ≤ (20*x 2 - 12) + 5*y 1 + 5*z 2 from H 2 1 2 (by decide)),
    (show 8 ≤ (20*x 3 - 12) + 5*y 0 + 5*z 2 from H 3 0 2 (by decide)),
    (show 8 ≤ (20*x 4 - 12) + 5*y 0 + 5*z 1 from H 4 0 1 (by decide))]

lemma case233 : Cert 2 3 3 := by
  intro x y z r s t hx hy hz H
  linarith only [
    hx.lo,
    hx.first,
    hy.mono (show (0 : Fin 5) ≤ 1 by decide),
    hy.lo,
    hy.first,
    hz.lo,
    hz.first,
    (show 8 ≤ 5*x 0 + 5*y 1 + (20*z 4 - 12) from H 0 1 4 (by decide)),
    (show 8 ≤ 5*x 0 + (20*y 3 - 12) + 5*z 2 from H 0 3 2 (by decide)),
    (show 8 ≤ 5*x 0 + (20*y 4 - 12) + 5*z 1 from H 0 4 1 (by decide)),
    (show 8 ≤ 5*x 1 + 5*y 1 + (20*z 3 - 12) from H 1 1 3 (by decide)),
    (show 8 ≤ 5*x 1 + 5*y 2 + 5*z 2 from H 1 2 2 (by decide)),
    (show 8 ≤ (20*x 2 - 12) + 5*y 2 + 5*z 1 from H 2 2 1 (by decide)),
    (show 8 ≤ (20*x 3 - 12) + 5*y 1 + 5*z 1 from H 3 1 1 (by decide)),
    (show 8 ≤ (20*x 4 - 12) + 5*y 0 + 5*z 1 from H 4 0 1 (by decide))]

lemma case234 : Cert 2 3 4 := by
  intro x y z r s t hx hy hz H
  linarith only [
    hx.hi,
    hx.first,
    hx.second,
    hy.lo,
    hy.first,
    hz.lo,
    hz.first,
    (show 8 ≤ 5*x 0 + 5*y 1 + (20*z 4 - 12) from H 0 1 4 (by decide)),
    (show 8 ≤ 5*x 0 + 5*y 2 + 5*z 3 from H 0 2 3 (by decide)),
    (show 8 ≤ 5*x 0 + (20*y 3 - 12) + 5*z 2 from H 0 3 2 (by decide)),
    (show 8 ≤ 5*x 0 + (20*y 4 - 12) + 5*z 1 from H 0 4 1 (by decide)),
    (show 8 ≤ 5*x 1 + 5*y 1 + 5*z 3 from H 1 1 3 (by decide)),
    (show 8 ≤ 5*x 1 + 5*y 2 + 5*z 2 from H 1 2 2 (by decide)),
    (show 8 ≤ (20*x 2 - 12) + 5*y 0 + 5*z 3 from H 2 0 3 (by decide)),
    (show 8 ≤ (20*x 2 - 12) + 5*y 1 + 5*z 2 from H 2 1 2 (by decide)),
    (show 8 ≤ (20*x 3 - 12) + 5*y 0 + 5*z 2 from H 3 0 2 (by decide)),
    (show 8 ≤ (20*x 3 - 12) + 5*y 1 + 5*z 1 from H 3 1 1 (by decide)),
    (show 8 ≤ (20*x 4 - 12) + 5*y 0 + 5*z 1 from H 4 0 1 (by decide))]

end CoprimeThirds.Rank.Five
