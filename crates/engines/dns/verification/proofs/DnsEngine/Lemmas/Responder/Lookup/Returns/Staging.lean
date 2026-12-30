import DnsEngine.Lemmas.Responder.Lookup.Returns.Names

/-! # Copying octets to the stage returns -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun DnsEffect.Responder.Write

namespace DnsResponderLookupReturns
variable {M Z R B O S X : Type} {MI : responder.Memory M Z R B O S X}

/-- `stage` returns, whether the octets fit or not. -/
theorem stage_returns (hlaw : DnsResponderArena.MemoryLawful MI) (s : responder.Server M Z R B O S X) (rp : responder.write.Reply)
    (x : Slice U8) (from_ length : Usize) : ∃ at_ s' rp', responder.write.Server.stage MI s rp x from_ length = ok (at_, s', rp') := by
  obtain ⟨st, back, view⟩ := hlaw.stage s.arenas.stage
  obtain ⟨copied, out, copy, fits, -⟩ := DnsResponderEcho.copy_spec x st from_ length rp.staged st.property x.property
  cases copied with
  | false => exact ⟨_, _, _, (stage_effect MI ..).mpr (.refused view.as_mut copy)⟩
  | true =>
    obtain ⟨grown, isGrown⟩ := DnsNameWire.usize_at (rp.staged.val + length.val) (le_trans (fits.mp rfl).2 st.property)
    exact ⟨_, _, _, (stage_effect MI ..).mpr (.copied view.as_mut copy isGrown)⟩

/-- Copying staged octets to the end of the staged octets ends. -/
private theorem again_copy_returns (from_ length at_ : Usize) : ∀ k (i : Usize) (out : Slice U8), length.val - i.val = k →
    from_.val + length.val ≤ out.length → at_.val + length.val ≤ out.length → ∃ r, AgainCopy from_ length at_ i out r
  | 0, i, out, left, _, _ => ⟨out, .done (by omega)⟩
  | k + 1, i, out, left, source, room => by
    obtain ⟨next, succ⟩ := DnsNameWire.usize_at (i.val + 1) (by scalar_tac)
    obtain ⟨at', isAt⟩ := DnsNameWire.usize_at (at_.val + i.val) (by scalar_tac)
    have read : from_.val + i.val < out.val.length := by simp only [Slice.length] at source; omega
    obtain ⟨r, rest⟩ := again_copy_returns from_ length at_ k next (out.set at' out.val[from_.val + i.val]) (by omega)
      (by simpa using source) (by simpa using room)
    exact ⟨r, .step (by omega) (List.getElem?_eq_getElem read) (by omega) (by simp [isAt]) succ rest⟩

/-- `stage_again` returns for a source that starts in the staged octets. -/
theorem stage_again_returns (hlaw : DnsResponderArena.MemoryLawful MI) (s : responder.Server M Z R B O S X) (rp : responder.write.Reply)
    {from_ : Usize} (length : Usize) (below : from_.val ≤ rp.staged.val)
    (staged : ∀ st, MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st → rp.staged.val ≤ st.length) :
    ∃ at_ s' rp', responder.write.Server.stage_again MI s rp from_ length = ok (at_, s', rp') := by
  obtain ⟨st, back, view⟩ := hlaw.stage s.arenas.stage
  have staged := staged st view.as_ref
  by_cases fits : from_.val + length.val ≤ rp.staged.val ∧ rp.staged.val + length.val ≤ st.length
  · obtain ⟨_, copy⟩ := again_copy_returns from_ length rp.staged _ 0#usize st rfl (by omega) fits.2
    obtain ⟨_, grown⟩ := DnsNameWire.usize_at (rp.staged.val + length.val) (le_trans fits.2 st.property)
    exact ⟨_, _, _, (stage_again_effect MI ..).mpr (.copied view.as_mut fits.1 fits.2 copy grown)⟩
  · exact ⟨_, _, _, (stage_again_effect MI ..).mpr (.refused view.as_mut below staged (by omega))⟩

end DnsResponderLookupReturns
