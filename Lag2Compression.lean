import BitcoinPipeline

namespace SHA256.Swan.BitcoinPipeline

section
variable {n : Nat} (S0 S1 : BitVec n → BitVec n) (K W : Nat → BitVec n)
  (iv : ShaState n)

/-- Reference after exactly the indicated number of rounds, before feed-forward. -/
def roundTrace : Nat → ShaState n
  | 0 => iv
  | j+1 => shaStep S0 S1 (K j) (W j) (roundTrace j)

/-- Fill the e-bank with its first two updates; the a-bank still holds IV words. -/
def lag2Fill : Lag2State n :=
  let e1 := iv.d + (iv.h + S1 iv.e + ch iv.e iv.f iv.g + K 0 + W 0)
  let e2 := iv.c + (iv.g + S1 e1 + ch e1 iv.e iv.f + K 1 + W 1)
  ⟨e2, e1, iv.e, iv.b + iv.f + (W 2 + K 2), iv.a, iv.b, iv.c, e1 - iv.d⟩

/-- At index j, the e-bank has advanced j+2 rounds and the a-bank j rounds. -/
def lag2Trace : Nat → Lag2State n
  | 0 => lag2Fill S1 K W iv
  | j+1 => lag2Step S0 S1 (W (j+3) + K (j+3)) (lag2Trace j)

theorem lag2Trace_inv (j : Nat) :
    Lag2Inv S0 S1 (K j) (W j) (K (j+1)) (W (j+1)) (K (j+2)) (W (j+2))
      (roundTrace S0 S1 K W iv j) (lag2Trace S0 S1 K W iv j) := by
  induction j with
  | zero => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | succ j ih =>
    exact (lag2_qr_step_exact S0 S1 _ _ _ _ _ _ (K (j+3)) (W (j+3)) _ _ ih).1

/-- Collect both banks at the end of j+3 rounds. Two trailing clocks complete
the delayed a-bank; the e-bank is sampled before those clocks. -/
def lag2Readout (j : Nat) : ShaState n :=
  let tr := lag2Trace S0 S1 K W iv
  ⟨(tr (j+3)).a2, (tr (j+3)).a3, (tr (j+3)).a4, (tr (j+2)).a4,
   (tr (j+1)).e0, (tr (j+1)).e1, (tr (j+1)).e2, (tr j).e2⟩

theorem lag2Readout_eq (j : Nat) :
    lag2Readout S0 S1 K W iv j = roundTrace S0 S1 K W iv (j+3) := by
  obtain ⟨_, _, hg, _⟩ := lag2Trace_inv S0 S1 K W iv j
  obtain ⟨he, hf, hg', _⟩ := lag2Trace_inv S0 S1 K W iv (j+1)
  obtain ⟨_, _, _, _, _, _, hc, _⟩ := lag2Trace_inv S0 S1 K W iv (j+2)
  obtain ⟨_, _, _, _, ha, hb, hc', _⟩ := lag2Trace_inv S0 S1 K W iv (j+3)
  unfold lag2Readout
  dsimp only
  rw [ha, hb, hc', hc, he, hf, hg', hg]
  rfl
end

def feedForward {n : Nat} (iv s : ShaState n) : ShaState n :=
  ⟨iv.a+s.a, iv.b+s.b, iv.c+s.c, iv.d+s.d,
   iv.e+s.e, iv.f+s.f, iv.g+s.g, iv.h+s.h⟩

/-- All eight output words, for any incoming chaining value and schedule. -/
theorem lag2_compression64 (K W : Nat → BitVec 32) (iv : ShaState 32) :
    feedForward iv (lag2Readout S0_32 S1_32 K W iv 61) =
    feedForward iv (roundTrace S0_32 S1_32 K W iv 64) :=
  congrArg (feedForward iv) (lag2Readout_eq S0_32 S1_32 K W iv 61)

end SHA256.Swan.BitcoinPipeline
