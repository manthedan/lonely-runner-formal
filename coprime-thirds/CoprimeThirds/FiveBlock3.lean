module

public import CoprimeThirds.FiveBase

@[expose] public section
namespace CoprimeThirds.Rank.Five

set_option maxHeartbeats 1000000

lemma case111 : Cert 1 1 1 := by
  intro x y z r s t hx hy hz H
  linarith only [
    hx.lo,
    hx.first,
    hy.lo,
    hy.first,
    hz.lo,
    hz.first,
    (show 8 ≤ 5*x 0 + (20*y 1 - 12) + (20*z 4 - 12) from H 0 1 4 (by decide)),
    (show 8 ≤ 5*x 0 + (20*y 3 - 12) + (20*z 2 - 12) from H 0 3 2 (by decide)),
    (show 8 ≤ (20*x 1 - 12) + (20*y 4 - 12) + 5*z 0 from H 1 4 0 (by decide)),
    (show 8 ≤ (20*x 2 - 12) + 5*y 0 + (20*z 3 - 12) from H 2 0 3 (by decide)),
    (show 8 ≤ (20*x 3 - 12) + (20*y 2 - 12) + 5*z 0 from H 3 2 0 (by decide)),
    (show 8 ≤ (20*x 4 - 12) + 5*y 0 + (20*z 1 - 12) from H 4 0 1 (by decide))]

lemma case112 : Cert 1 1 2 := by
  intro x y z r s t hx hy hz H
  linarith only [
    hx.lo,
    hx.after 1 (by decide),
    hx.first,
    hy.lo,
    hy.after 1 (by decide),
    hy.hi,
    hy.first,
    hz.mono (show (2 : Fin 5) ≤ 3 by decide),
    hz.mono (show (3 : Fin 5) ≤ 4 by decide),
    hz.lo,
    hz.after 2 (by decide),
    hz.first,
    (show 8 ≤ 5*x 0 + (20*y 4 - 12) + 5*z 1 from H 0 4 1 (by decide)),
    (show 8 ≤ (20*x 2 - 12) + (20*y 3 - 12) + 5*z 0 from H 2 3 0 (by decide)),
    (show 8 ≤ (20*x 3 - 12) + (20*y 2 - 12) + 5*z 0 from H 3 2 0 (by decide)),
    (show 8 ≤ (20*x 4 - 12) + 5*y 0 + 5*z 1 from H 4 0 1 (by decide))]

lemma case113 : Cert 1 1 3 := by
  intro x y z r s t hx hy hz H
  linarith only [
    hx.mono (show (1 : Fin 5) ≤ 2 by decide),
    hx.mono (show (3 : Fin 5) ≤ 4 by decide),
    hx.after 1 (by decide),
    hx.hi,
    hx.first,
    hy.mono (show (1 : Fin 5) ≤ 2 by decide),
    hy.after 1 (by decide),
    hy.hi,
    hy.first,
    hz.mono (show (3 : Fin 5) ≤ 4 by decide),
    hz.lo,
    hz.after 3 (by decide),
    hz.first,
    (show 8 ≤ 5*x 0 + (20*y 3 - 12) + 5*z 2 from H 0 3 2 (by decide)),
    (show 8 ≤ 5*x 0 + (20*y 4 - 12) + 5*z 1 from H 0 4 1 (by decide)),
    (show 8 ≤ (20*x 3 - 12) + 5*y 0 + 5*z 2 from H 3 0 2 (by decide)),
    (show 8 ≤ (20*x 4 - 12) + 5*y 0 + 5*z 1 from H 4 0 1 (by decide))]

lemma case114 : Cert 1 1 4 := by
  intro x y z r s t hx hy hz H
  linarith only [
    hx.mono (show (2 : Fin 5) ≤ 3 by decide),
    hx.hi,
    hx.first,
    hy.mono (show (3 : Fin 5) ≤ 4 by decide),
    hy.hi,
    hy.first,
    hz.mono (show (0 : Fin 5) ≤ 1 by decide),
    hz.mono (show (1 : Fin 5) ≤ 2 by decide),
    hz.lo,
    hz.after 4 (by decide),
    hz.first,
    (show 8 ≤ 5*x 0 + (20*y 2 - 12) + 5*z 3 from H 0 2 3 (by decide)),
    (show 8 ≤ 5*x 0 + (20*y 3 - 12) + 5*z 2 from H 0 3 2 (by decide)),
    (show 8 ≤ (20*x 1 - 12) + (20*y 1 - 12) + 5*z 3 from H 1 1 3 (by decide)),
    (show 8 ≤ (20*x 2 - 12) + 5*y 0 + 5*z 3 from H 2 0 3 (by decide)),
    (show 8 ≤ (20*x 4 - 12) + 5*y 0 + 5*z 1 from H 4 0 1 (by decide))]

lemma case115 : Cert 1 1 5 := by
  intro x y z r s t hx hy hz H
  linarith only [
    hx.first,
    hx.second,
    hy.first,
    hy.second,
    hz.lo,
    hz.first,
    (show 8 ≤ 5*x 0 + (20*y 1 - 12) + 5*z 4 from H 0 1 4 (by decide)),
    (show 8 ≤ 5*x 0 + (20*y 2 - 12) + 5*z 3 from H 0 2 3 (by decide)),
    (show 8 ≤ 5*x 0 + (20*y 3 - 12) + 5*z 2 from H 0 3 2 (by decide)),
    (show 8 ≤ 5*x 0 + (20*y 4 - 12) + 5*z 1 from H 0 4 1 (by decide)),
    (show 8 ≤ (20*x 1 - 12) + 5*y 0 + 5*z 4 from H 1 0 4 (by decide)),
    (show 8 ≤ (20*x 2 - 12) + 5*y 0 + 5*z 3 from H 2 0 3 (by decide)),
    (show 8 ≤ (20*x 3 - 12) + 5*y 0 + 5*z 2 from H 3 0 2 (by decide)),
    (show 8 ≤ (20*x 4 - 12) + 5*y 0 + 5*z 1 from H 4 0 1 (by decide))]

lemma case122 : Cert 1 2 2 := by
  intro x y z r s t hx hy hz H
  linarith only [
    hx.mono (show (1 : Fin 5) ≤ 2 by decide),
    hx.lo,
    hx.after 1 (by decide),
    hx.hi,
    hx.first,
    hy.mono (show (0 : Fin 5) ≤ 1 by decide),
    hy.mono (show (2 : Fin 5) ≤ 3 by decide),
    hy.lo,
    hy.after 2 (by decide),
    hy.first,
    hz.mono (show (2 : Fin 5) ≤ 3 by decide),
    hz.lo,
    hz.after 2 (by decide),
    hz.first,
    (show 8 ≤ 5*x 0 + 5*y 1 + (20*z 4 - 12) from H 0 1 4 (by decide)),
    (show 8 ≤ 5*x 0 + (20*y 4 - 12) + 5*z 1 from H 0 4 1 (by decide)),
    (show 8 ≤ (20*x 3 - 12) + 5*y 1 + 5*z 1 from H 3 1 1 (by decide)),
    (show 8 ≤ (20*x 4 - 12) + 5*y 0 + 5*z 1 from H 4 0 1 (by decide))]

lemma case123 : Cert 1 2 3 := by
  intro x y z r s t hx hy hz H
  linarith only [
    hx.lo,
    hx.after 1 (by decide),
    hx.first,
    hy.lo,
    hy.after 2 (by decide),
    hy.first,
    hz.mono (show (0 : Fin 5) ≤ 1 by decide),
    hz.mono (show (1 : Fin 5) ≤ 2 by decide),
    hz.lo,
    hz.after 3 (by decide),
    hz.first,
    (show 8 ≤ 5*x 0 + 5*y 1 + (20*z 4 - 12) from H 0 1 4 (by decide)),
    (show 8 ≤ 5*x 0 + (20*y 3 - 12) + 5*z 2 from H 0 3 2 (by decide)),
    (show 8 ≤ 5*x 0 + (20*y 4 - 12) + 5*z 1 from H 0 4 1 (by decide)),
    (show 8 ≤ (20*x 2 - 12) + 5*y 1 + 5*z 2 from H 2 1 2 (by decide)),
    (show 8 ≤ (20*x 3 - 12) + 5*y 1 + 5*z 1 from H 3 1 1 (by decide)),
    (show 8 ≤ (20*x 4 - 12) + 5*y 1 + 5*z 0 from H 4 1 0 (by decide))]

end CoprimeThirds.Rank.Five
