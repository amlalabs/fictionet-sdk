import RfcFormTcpReading
import TcpLayer.Lemmas.Timers.Rto.Rfc.SndStateWnd
import TcpLayer.Lemmas.Timers.Tick.Reads.Lists

/-! # Before a connection has sent its SYN, its timer runs for the segment that the layer below put off first

`deferredRtoOrigin` reads the first `lowerDeferred` of such a log (`origin_logged`), and there is one after each
(`origin_of_put_off`). -/

open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.SendStream

set_option autoImplicit false

namespace TcpLayerLate

variable {Message : Type} {a : Agreed} {tr : List (Entry Message)} {e : Entry Message}

theorem idle_of_unsent {p : List Event} (unsent : (sndState a p).iss = none) :
    earliestOutstanding a p = none ∧ zeroWindowRegime a p = false := by
  simp [earliestOutstanding, zeroWindowRegime, unsent, TcpLayerTopCloseRowEnd.synAcked_of_iss_none a p unsent]

private theorem unsent_before (unsent : (sndState a (proj (tr ++ [e]))).iss = none) : (sndState a (proj tr)).iss = none := by
  rw [proj_append] at unsent
  cases is : e.event? with
  | none => simpa [proj, is] using unsent
  | some w => exact iss_none_before (by simpa [proj, is] using unsent)

private theorem origin_step (unsent : (sndState a (proj (tr ++ [e]))).iss = none) : deferredRtoOrigin a (tr ++ [e]) =
    match e with
    | .lowerDeferred t seq syn => some ((deferredRtoOrigin a tr).getD ⟨t, seq, syn, none⟩)
    | .wire (.closed _ _) => none
    | _ => deferredRtoOrigin a tr := by
  have ⟨idle, open_⟩ := idle_of_unsent (unsent_before unsent)
  have stays := (idle_of_unsent unsent).2
  cases e with
  | sent x m => rw [deferredRtoOrigin_snoc_sent, ite_eq_right (by simp [isWindowProbe, windowWaits, open_])]
  | lowerDeferred t seq syn =>
    cases was : deferredRtoOrigin a tr with
    | none => simp [deferredRtoOrigin_snoc_lowerDeferred a tr t seq syn idle was, open_]
    | some d => simp [deferredRtoOrigin_snoc_putOff_again a tr t seq syn was, open_]
  | wire w => cases w <;> simp [deferredRtoOrigin, prefixes_append_singleton]
  | received r m =>
    unfold deferredRtoOrigin
    rw [prefixes_append_singleton, List.foldl_append, List.foldl_cons, List.foldl_nil]
    simp [idle, open_, stays]
  | _ => simp [deferredRtoOrigin, prefixes_append_singleton]

theorem origin_logged (unsent : (sndState a (proj tr)).iss = none) {d : DeferredSend} (origin : deferredRtoOrigin a tr = some d) :
    .lowerDeferred d.time d.seq d.syn ∈ tr := by
  induction tr using List.reverseRecOn with
  | nil => cases origin
  | append_singleton tr e ih =>
    have old := ih (unsent_before unsent)
    rw [origin_step unsent] at origin
    split at origin
    · cases was : deferredRtoOrigin a tr with
      | none => rw [was] at origin; cases origin; simp
      | some => rw [was] at origin; exact List.mem_append_left _ (old (was.trans origin))
    · cases origin
    · exact List.mem_append_left _ (old origin)

theorem origin_of_put_off (unsent : (sndState a (proj tr)).iss = none) (times : EntryTimesOk tr)
    (open_ : ended (proj tr) = false) {t : Nat} {seq : UInt32} {syn : Bool} (put : .lowerDeferred t seq syn ∈ tr) :
    ∃ d, deferredRtoOrigin a tr = some d ∧ d.time ≤ t := by
  induction tr using List.reverseRecOn with
  | nil => cases put
  | append_singleton tr e ih =>
    rw [proj_append] at open_
    have still : ended (proj tr) = false := TcpLayerTopTimersTickReads.ended_of_ended_append_false open_
    rw [origin_step unsent]
    rcases List.mem_append.mp put with old | new
    · obtain ⟨d, origin, early⟩ := ih (unsent_before unsent) (fun i j less x y first second => times i j less x y
        (List.getElem?_append_left (List.getElem?_eq_some_iff.mp first).1 ▸ first)
        (List.getElem?_append_left (List.getElem?_eq_some_iff.mp second).1 ▸ second)) still old
      rw [origin]
      split
      · exact ⟨d, rfl, early⟩
      · simp [proj, Uniq.ended_snoc, Entry.event?] at open_
      · exact ⟨d, rfl, early⟩
    · cases List.mem_singleton.mp new
      cases was : deferredRtoOrigin a tr with
      | none => exact ⟨_, rfl, le_rfl⟩
      | some d =>
        refine ⟨d, rfl, ?_⟩
        obtain ⟨i, inside, at_⟩ := List.mem_iff_getElem.mp (origin_logged (unsent_before unsent) was)
        have := times i tr.length inside _ _ ((List.getElem?_append_left inside).trans (List.getElem?_eq_getElem inside))
          List.getElem?_concat_length
        rwa [at_] at this

end TcpLayerLate
