module

public import CoprimeThirds.FiveBase

@[expose] public section
namespace CoprimeThirds.Rank.Five

set_option maxHeartbeats 1000000

lemma case344 : Cert 3 4 4 := by
  intro x y z r s t hx hy hz H
  linarith only [
    hx.before 2 (by decide),
    hx.first,
    hy.lo,
    hy.first,
    hz.lo,
    hz.first,
    (show 8 ≤ 5*x 0 + 5*y 1 + (20*z 4 - 12) from H 0 1 4 (by decide)),
    (show 8 ≤ 5*x 0 + 5*y 2 + 5*z 3 from H 0 2 3 (by decide)),
    (show 8 ≤ 5*x 0 + (20*y 4 - 12) + 5*z 1 from H 0 4 1 (by decide)),
    (show 8 ≤ 5*x 1 + 5*y 1 + 5*z 3 from H 1 1 3 (by decide)),
    (show 8 ≤ 5*x 1 + 5*y 2 + 5*z 2 from H 1 2 2 (by decide)),
    (show 8 ≤ 5*x 1 + 5*y 3 + 5*z 1 from H 1 3 1 (by decide)),
    (show 8 ≤ 5*x 2 + 5*y 0 + 5*z 3 from H 2 0 3 (by decide)),
    (show 8 ≤ 5*x 2 + 5*y 1 + 5*z 2 from H 2 1 2 (by decide)),
    (show 8 ≤ 5*x 2 + 5*y 3 + 5*z 0 from H 2 3 0 (by decide)),
    (show 8 ≤ (20*x 3 - 12) + 5*y 0 + 5*z 2 from H 3 0 2 (by decide)),
    (show 8 ≤ (20*x 3 - 12) + 5*y 2 + 5*z 0 from H 3 2 0 (by decide)),
    (show 8 ≤ (20*x 4 - 12) + 5*y 0 + 5*z 1 from H 4 0 1 (by decide))]

lemma case345 : Cert 3 4 5 := by
  intro x y z r s t hx hy hz H
  linarith only [
    hx.mono (show (1 : Fin 5) ≤ 2 by decide),
    hx.before 2 (by decide),
    hx.first,
    hy.mono (show (2 : Fin 5) ≤ 3 by decide),
    hy.before 3 (by decide),
    hy.first,
    hz.first,
    (show 8 ≤ 5*x 0 + 5*y 1 + 5*z 4 from H 0 1 4 (by decide)),
    (show 8 ≤ 5*x 0 + 5*y 2 + 5*z 3 from H 0 2 3 (by decide)),
    (show 8 ≤ 5*x 0 + (20*y 4 - 12) + 5*z 1 from H 0 4 1 (by decide)),
    (show 8 ≤ 5*x 1 + 5*y 0 + 5*z 4 from H 1 0 4 (by decide)),
    (show 8 ≤ 5*x 1 + 5*y 1 + 5*z 3 from H 1 1 3 (by decide)),
    (show 8 ≤ 5*x 1 + 5*y 2 + 5*z 2 from H 1 2 2 (by decide)),
    (show 8 ≤ 5*x 1 + 5*y 3 + 5*z 1 from H 1 3 1 (by decide)),
    (show 8 ≤ 5*x 2 + 5*y 3 + 5*z 0 from H 2 3 0 (by decide)),
    (show 8 ≤ (20*x 3 - 12) + 5*y 1 + 5*z 1 from H 3 1 1 (by decide)),
    (show 8 ≤ (20*x 4 - 12) + 5*y 0 + 5*z 1 from H 4 0 1 (by decide))]

lemma case355 : Cert 3 5 5 := by
  intro x y z r s t hx hy hz H
  linarith only [
    hx.mono (show (1 : Fin 5) ≤ 2 by decide),
    hx.mono (show (3 : Fin 5) ≤ 4 by decide),
    hx.before 2 (by decide),
    hx.after 3 (by decide),
    hx.first,
    hy.mono (show (3 : Fin 5) ≤ 4 by decide),
    hy.first,
    hz.first,
    (show 8 ≤ 5*x 0 + 5*y 1 + 5*z 4 from H 0 1 4 (by decide)),
    (show 8 ≤ 5*x 1 + 5*y 2 + 5*z 2 from H 1 2 2 (by decide)),
    (show 8 ≤ 5*x 1 + 5*y 3 + 5*z 1 from H 1 3 1 (by decide)),
    (show 8 ≤ 5*x 2 + 5*y 0 + 5*z 3 from H 2 0 3 (by decide)),
    (show 8 ≤ 5*x 2 + 5*y 3 + 5*z 0 from H 2 3 0 (by decide))]

lemma case444 : Cert 4 4 4 := by
  intro x y z r s t hx hy hz H
  linarith only [
    hx.before 3 (by decide),
    hx.first,
    hy.before 3 (by decide),
    hy.first,
    hz.before 3 (by decide),
    hz.first,
    (show 8 ≤ 5*x 0 + 5*y 1 + (20*z 4 - 12) from H 0 1 4 (by decide)),
    (show 8 ≤ 5*x 0 + 5*y 3 + 5*z 2 from H 0 3 2 (by decide)),
    (show 8 ≤ 5*x 0 + (20*y 4 - 12) + 5*z 1 from H 0 4 1 (by decide)),
    (show 8 ≤ 5*x 1 + 5*y 1 + 5*z 3 from H 1 1 3 (by decide)),
    (show 8 ≤ 5*x 1 + 5*y 2 + 5*z 2 from H 1 2 2 (by decide)),
    (show 8 ≤ 5*x 1 + 5*y 3 + 5*z 1 from H 1 3 1 (by decide)),
    (show 8 ≤ 5*x 2 + 5*y 0 + 5*z 3 from H 2 0 3 (by decide)),
    (show 8 ≤ 5*x 2 + 5*y 1 + 5*z 2 from H 2 1 2 (by decide)),
    (show 8 ≤ 5*x 3 + 5*y 0 + 5*z 2 from H 3 0 2 (by decide)),
    (show 8 ≤ 5*x 3 + 5*y 2 + 5*z 0 from H 3 2 0 (by decide)),
    (show 8 ≤ (20*x 4 - 12) + 5*y 0 + 5*z 1 from H 4 0 1 (by decide)),
    (show 8 ≤ (20*x 4 - 12) + 5*y 1 + 5*z 0 from H 4 1 0 (by decide))]

lemma case445 : Cert 4 4 5 := by
  intro x y z r s t hx hy hz H
  linarith only [
    hx.after 4 (by decide),
    hx.first,
    hx.second,
    hy.after 4 (by decide),
    hy.first,
    hy.second,
    hz.mono (show (1 : Fin 5) ≤ 2 by decide),
    hz.mono (show (3 : Fin 5) ≤ 4 by decide),
    hz.lo,
    hz.first,
    (show 8 ≤ 5*x 0 + 5*y 1 + 5*z 4 from H 0 1 4 (by decide)),
    (show 8 ≤ 5*x 0 + 5*y 3 + 5*z 2 from H 0 3 2 (by decide)),
    (show 8 ≤ 5*x 1 + 5*y 2 + 5*z 2 from H 1 2 2 (by decide)),
    (show 8 ≤ 5*x 1 + 5*y 3 + 5*z 1 from H 1 3 1 (by decide)),
    (show 8 ≤ 5*x 2 + 5*y 0 + 5*z 3 from H 2 0 3 (by decide)),
    (show 8 ≤ 5*x 3 + 5*y 1 + 5*z 1 from H 3 1 1 (by decide)),
    (show 8 ≤ 5*x 3 + 5*y 2 + 5*z 0 from H 3 2 0 (by decide))]

lemma case455 : Cert 4 5 5 := by
  intro x y z r s t hx hy hz H
  linarith only [
    hx.mono (show (1 : Fin 5) ≤ 2 by decide),
    hx.mono (show (2 : Fin 5) ≤ 3 by decide),
    hx.after 4 (by decide),
    hx.first,
    hx.second,
    hy.first,
    hz.first,
    (show 8 ≤ 5*x 0 + 5*y 3 + 5*z 2 from H 0 3 2 (by decide)),
    (show 8 ≤ 5*x 0 + 5*y 4 + 5*z 1 from H 0 4 1 (by decide)),
    (show 8 ≤ 5*x 1 + 5*y 0 + 5*z 4 from H 1 0 4 (by decide)),
    (show 8 ≤ 5*x 1 + 5*y 1 + 5*z 3 from H 1 1 3 (by decide)),
    (show 8 ≤ 5*x 1 + 5*y 2 + 5*z 2 from H 1 2 2 (by decide)),
    (show 8 ≤ 5*x 2 + 5*y 3 + 5*z 0 from H 2 3 0 (by decide)),
    (show 8 ≤ 5*x 3 + 5*y 2 + 5*z 0 from H 3 2 0 (by decide))]

lemma case555 : Cert 5 5 5 := by
  intro x y z r s t hx hy hz H
  linarith only [
    hx.mono (show (1 : Fin 5) ≤ 2 by decide),
    hx.mono (show (2 : Fin 5) ≤ 3 by decide),
    hx.first,
    hy.mono (show (2 : Fin 5) ≤ 3 by decide),
    hy.first,
    hz.mono (show (2 : Fin 5) ≤ 3 by decide),
    hz.first,
    (show 8 ≤ 5*x 0 + 5*y 4 + 5*z 1 from H 0 4 1 (by decide)),
    (show 8 ≤ 5*x 1 + 5*y 0 + 5*z 4 from H 1 0 4 (by decide)),
    (show 8 ≤ 5*x 1 + 5*y 2 + 5*z 2 from H 1 2 2 (by decide)),
    (show 8 ≤ 5*x 4 + 5*y 1 + 5*z 0 from H 4 1 0 (by decide))]

end CoprimeThirds.Rank.Five
