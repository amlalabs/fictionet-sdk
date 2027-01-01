import TcpProtoSpec.Endpoint.Mandatory

/-! # Checking the first SYN's number on a log

`IsnShown` asks for a microsecond at which the clock shows the number. A log that keeps the rule names one
(`IsnShownAt`); for a log that breaks it, `IsnShown.near` is a check without one. -/

set_option autoImplicit false

namespace TcpProtoSpec

variable {Message : Type} {net : Network} {cfg : LocalConfig} {a : Agreed} {tr : List (Entry Message)} {x : Tx}

/-- `IsnShown` at the microsecond `chosen`. -/
def IsnShownAt (chosen : Nat) (net : Network) (cfg : LocalConfig) (a : Agreed) (tr : List (Entry Message)) (x : Tx) : Prop :=
  x.seg.header.flags.syn = true → (sndState a (proj tr)).iss = none →
    (∃ e ∈ tr, e.creates = true ∧ e.time ≤ chosen / 1000) ∧ chosen / 1000 ≤ x.t ∧ x.seg.header.seq =
      UInt32.ofNat (cfg.isnClock chosen + cfg.isnOffset net x.seg.header.srcPort x.seg.header.dstPort)

instance (chosen : Nat) : Decidable (IsnShownAt chosen net cfg a tr x) := by unfold IsnShownAt; infer_instance

theorem IsnShownAt.shown {chosen : Nat} (at_ : IsnShownAt chosen net cfg a tr x) : IsnShown net cfg a tr x :=
  fun syn unsent =>
    have ⟨⟨e, there, creates, after⟩, before, number⟩ := at_ syn unsent
    ⟨e, there, creates, chosen, after, before, number⟩

/-- One microsecond for the first SYN of a log. -/
theorem IsnClockDrivenOk.of_time {reopened : Bool} (chosen : Nat)
    (shown : ∀ pe ∈ prefixes tr, match pe.2 with | .sent x _ => IsnShownAt chosen net cfg a pe.1 x | _ => True) :
    IsnClockDrivenOk net cfg a tr reopened := fun _ ⟨_, e⟩ there => by
  have at_ := shown _ there
  cases e <;> first | exact at_.shown | trivial

/-- A clock that counts every 4 microseconds goes at most 250 numbers a millisecond from the creation to the send. -/
theorem IsnShown.near (shown : IsnShown net cfg a tr x) {origin : Nat} (clock : ∀ m, cfg.isnClock m = m / 4 + origin)
    (syn : x.seg.header.flags.syn = true) (unsent : (sndState a (proj tr)).iss = none) :
    ∃ e ∈ tr, e.creates = true ∧ e.time ≤ x.t ∧ (x.seg.header.seq - UInt32.ofNat
      (250 * e.time + origin + cfg.isnOffset net x.seg.header.srcPort x.seg.header.dstPort)).toNat < 250 * (x.t - e.time + 1) := by
  obtain ⟨e, there, creates, chosen, after, before, number⟩ := shown syn unsent
  refine ⟨e, there, creates, after.trans before, ?_⟩
  rw [number, clock, ← UInt32.ofNat_sub (by omega), UInt32.toNat_ofNat']
  exact (Nat.mod_le _ _).trans_lt (by omega)

end TcpProtoSpec
