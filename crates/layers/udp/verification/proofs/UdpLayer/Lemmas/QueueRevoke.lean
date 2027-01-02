import UdpLayer.Lemmas.Queue

/-! # Revoking a queue's sends from 0.0.0.0

`Queue::revoke_unspecified port` marks every queued send from 0.0.0.0 on
`port` under a bootstrap permission (`SourceCheck::Unspecified`) as queued
under one that has ended (`SourceCheck::Revoked`), and changes nothing else:
`revoke_view` reads it on the list of entries, each entry `revokeMeta port`. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp UdpLayerRfc

set_option autoImplicit false

namespace UdpQueue

variable {M P : Type}
  (refM : core.convert.AsRef M (Slice Meta)) (mutM : core.convert.AsMut M (Slice Meta))
  (refP : core.convert.AsRef P (Slice U8)) (mutP : core.convert.AsMut P (Slice U8))

/-- The entry `m` after `revoke_unspecified port`: `SourceCheck::Revoked` in
place of `SourceCheck::Unspecified` when it was queued from `port`, else `m`. -/
def revokeMeta (port : U16) (m : Meta) : Meta :=
  match m.entry with
  | .Outbound sp .Unspecified tos ttl df opts =>
      if sp = port then { m with entry := .Outbound sp .Revoked tos ttl df opts } else m
  | _ => m

/-- Revoking changes at most an entry's source check. -/
theorem revokeMeta_rest (port : U16) (m : Meta) :
    revokeMeta port m = { m with entry := (revokeMeta port m).entry } := by
  unfold revokeMeta
  split
  · split <;> rfl
  · rfl

/-- It moves no entry's octets. -/
theorem runs_revoked {es : List Meta} (port : U16) : (es.map (revokeMeta port)).map run = es.map run :=
  runs_same (List.forall₂_map_left_iff.2 (List.forall₂_same.2 fun m _ => by rw [revokeMeta_rest]; rfl))

/-- It changes no entry's neighbour lookup. -/
theorem revokeMeta_wait (port : U16) (m : Meta) : (revokeMeta port m).wait_v6 = m.wait_v6 := by
  rw [revokeMeta_rest]

/-- What the loop of `revoke_unspecified` leaves from entry `seen` on:
entries `met'` as many as `met`, the slots before `seen` as they were, and
each queued entry's slot from `seen` on revoked (`revokeMeta`). -/
structure RevokeLoopOut (port : U16) (start len entries : Usize) (es : List Meta) (seen : Usize)
    (t : M) (met : Slice Meta) (t' : M) (met' : Slice Meta) : Prop where
  /-- The call. -/
  call : Queue.revoke_unspecified_loop refM mutM t start len port entries seen = ok t'
  /-- The entries written. -/
  metas : refM.as_ref t' = ok met'
  /-- As many entries. -/
  length : met'.length = met.length
  /-- The slots before `seen` keep what they hold. -/
  before : ∀ j, j < seen.val → met'.val[(start.val + j) % entries.val]? =
    met.val[(start.val + j) % entries.val]?
  /-- Each queued entry from `seen` on is revoked. -/
  after : ∀ j (hj : j < es.length), seen.val ≤ j →
    met'.val[(start.val + j) % entries.val]? = some (revokeMeta port es[j])

/-- The loop of `revoke_unspecified`: from entry `seen` on, each queued
entry's slot is revoked; the slots before `seen` keep what they hold. -/
theorem revoke_loop_spec
    (hM : Lawful refM mutM) (port : U16) (start len entries : Usize)
    (hlen : len.val ≤ entries.val) (hst : 0 < entries.val → start.val < entries.val)
    (hfit : entries.val + entries.val ≤ Usize.max) (es : List Meta) (hes : es.length = len.val) :
    ∀ (k : Nat) (seen : Usize) (t : M) (met : Slice Meta), len.val - seen.val = k →
      seen.val ≤ len.val → refM.as_ref t = ok met → met.length = entries.val →
      (∀ j (hj : j < es.length), seen.val ≤ j →
        met.val[(start.val + j) % entries.val]? = some es[j]) →
      ∃ t' met', RevokeLoopOut refM mutM port start len entries es seen t met t' met' := by
  intro k
  induction k with
  | zero =>
    intro seen t met hk hle hm hml _
    refine ⟨t, met, {
      call := ?_, metas := hm, length := rfl, before := fun _ _ => rfl,
      after := fun j hj hj' => by omega }⟩
    rw [Queue.revoke_unspecified_loop]
    have : ¬ seen < len := by scalar_tac
    simp [this]
  | succ k ih =>
    intro seen t met hk hle hm hml hslots
    have hlt : seen.val < len.val := by omega
    have hent : 0 < entries.val := by omega
    obtain ⟨i2, hi2, hi2v⟩ := ok_of_spec (Usize.add_spec (x := start) (y := seen) (by scalar_tac))
    obtain ⟨slot, hslot, hslotv⟩ := wrap_slot_spec i2 entries hent
    have hslotlt : slot.val < met.length := by
      rw [hslotv, hml]; exact Nat.mod_lt _ hent
    have hsl : slot.val = (start.val + seen.val) % entries.val := by rw [hslotv, hi2v]
    have hseen : seen.val < es.length := by omega
    have hmeq : met.val[slot.val]'hslotlt = es[seen.val] := by
      have := hslots seen.val hseen (le_refl _)
      rw [← hsl, List.getElem?_eq_getElem hslotlt, Option.some.injEq] at this
      exact this
    obtain ⟨m, hmi, hmv⟩ := ok_of_spec (Slice.index_usize_spec met slot hslotlt)
    obtain ⟨seen1, hseen1, hseen1v⟩ := ok_of_spec (Usize.add_spec (x := seen) (y := 1#usize)
      (by scalar_tac))
    have hseen1' : seen1.val = seen.val + 1 := by rw [hseen1v]; rfl
    have hm_es : m = es[seen.val] := by rw [hmv, ← hmeq]
    have hc : seen < len := by scalar_tac
    have hother : ∀ j, j < es.length → j ≠ seen.val →
        (start.val + j) % entries.val ≠ slot.val := by
      intro j hj hne
      rw [hsl]
      rcases Nat.lt_or_gt_of_ne hne with h | h
      · exact UdpQueue.mod_ne h (by omega)
      · exact fun e => UdpQueue.mod_ne h (by omega) e.symm
    -- The step that leaves the entry as it is.
    have skip : revokeMeta port m = m →
        Queue.revoke_unspecified_loop refM mutM t start len port entries seen =
          Queue.revoke_unspecified_loop refM mutM t start len port entries seen1 →
        ∃ t' met', RevokeLoopOut refM mutM port start len entries es seen t met t' met' := by
      intro hkeep hstep
      obtain ⟨t', met', hih⟩ :=
        ih seen1 t met (by omega) (by omega) hm hml (fun j hj hj' => hslots j hj (by omega))
      refine ⟨t', met', {
        call := (by rw [hstep]; exact hih.call), metas := hih.metas,
        length := hih.length, before := fun j hj => hih.before j (by omega),
        after := fun j hj hj' => ?_ }⟩
      by_cases hjs : j = seen.val
      · subst hjs
        rw [hih.before seen.val (by omega), hslots seen.val hseen (le_refl _), ← hm_es, hkeep]
      · exact hih.after j hj (by omega)
    cases hent' : m.entry with
    | Outbound sp sc tos hl df opts =>
      cases sc
      case Unspecified =>
        by_cases hp : sp = port
        · subst hp
          obtain ⟨back, hmut, hback⟩ := lawful_of hM hm
          set m' : Meta := { m with entry := .Outbound sp .Revoked tos hl df opts } with hm'def
          set s2 := met.set slot m' with hs2
          have hs2l : s2.length = met.length := by rw [hs2]; simp
          have hm2 : refM.as_ref (back s2) = ok s2 := hback s2 hs2l
          have hs2v : ∀ j (hj : j < es.length), seen1.val ≤ j →
              s2.val[(start.val + j) % entries.val]? = some es[j] := by
            intro j hj hj'
            have hne : (start.val + j) % entries.val ≠ slot.val := hother j hj (by omega)
            rw [hs2, Slice.set_val_eq, List.getElem?_set_ne (Ne.symm hne)]
            exact hslots j hj (by omega)
          obtain ⟨t', met', hih⟩ :=
            ih seen1 (back s2) s2 (by omega) (by omega) hm2 (by rw [hs2l, hml]) hs2v
          refine ⟨t', met', {
            call := ?_, metas := hih.metas, length := by rw [hih.length, hs2l],
            before := fun j hj => ?_, after := fun j hj hj' => ?_ }⟩
          · rw [Queue.revoke_unspecified_loop]
            simp [hc, hi2, hslot, hm, hmi, hent', hmut, hseen1, Slice.index_mut_usize]
            exact hih.call
          · rw [hih.before j (by omega), hs2, Slice.set_val_eq]
            have hne : (start.val + j) % entries.val ≠ slot.val := hother j (by omega) (by omega)
            rw [List.getElem?_set_ne (Ne.symm hne)]
          · by_cases hjs : j = seen.val
            · subst hjs
              rw [hih.before seen.val (by omega), hs2, Slice.set_val_eq, ← hsl,
                List.getElem?_set_self (by simpa using hslotlt), ← hm_es]
              simp [revokeMeta, hent', hm'def]
            · exact hih.after j hj (by omega)
        · exact skip (by simp [revokeMeta, hent', hp])
            (by rw [Queue.revoke_unspecified_loop]; simp [hc, hi2, hslot, hm, hmi, hent', hp, hseen1])
      all_goals
        exact skip (by simp [revokeMeta, hent'])
          (by rw [Queue.revoke_unspecified_loop]; simp [hc, hi2, hslot, hm, hmi, hent', hseen1])
    | Datagram _ _ _ =>
      exact skip (by simp [revokeMeta, hent'])
        (by rw [Queue.revoke_unspecified_loop]; simp [hc, hi2, hslot, hm, hmi, hent', hseen1])

/-- `revoke_unspecified` rewrites only the entries. -/
theorem revoke_rest {q q' : Queue M P} {port : U16}
    (h : Queue.revoke_unspecified refM mutM refP mutP q port = ok q') : q' = { q with «meta» := q'.meta } := by
  unfold Queue.revoke_unspecified at h
  obtain ⟨s, _, h1⟩ := Library.bind_eq_ok.mp h
  obtain ⟨t, _, h2⟩ := Library.bind_eq_ok.mp h1
  rw [← Library.ok_inj h2]

/-- What `revoke_unspecified port` leaves of a queue `q` holding `es`: the
queue with its entries rewritten, holding `es` each revoked. -/
structure RevokeOut (q : Queue M P) (es : List Meta) (pay : Slice U8) (port : U16) (q' : Queue M P)
    (met' : Slice Meta) : Prop where
  /-- The call. -/
  call : Queue.revoke_unspecified refM mutM refP mutP q port = ok q'
  /-- Only the entries are rewritten. -/
  rest : q' = { q with «meta» := q'.meta }
  /-- As many entries fit. -/
  room : ∀ met, refM.as_ref q.meta = ok met → met'.length = met.length
  /-- The queue holds the entries revoked. -/
  view : View refM refP q' (es.map (revokeMeta port)) met' pay

/-- `revoke_unspecified` leaves the queue holding its entries, each revoked. -/
theorem revoke_view
    (hM : Lawful refM mutM)
    {q : Queue M P} {es : List Meta} {met : Slice Meta} {pay : Slice U8}
    (v : View refM refP q es met pay) (port : U16) :
    ∃ q' met', RevokeOut refM mutM refP mutP q es pay port q' met' := by
  have hml := slice_len_val met
  obtain ⟨t', met', hlo⟩ :=
    revoke_loop_spec refM mutM hM port q.start q.len (Slice.len met)
      (by rw [hml]; exact v.room) (by rw [hml]; exact v.start)
      (by rw [hml]; exact v.fitsM) es v.len.symm (q.len.val - 0) 0#usize q.meta met
      (by simp) (by simp) v.hmeta hml.symm
      (fun j hj _ => by rw [hml]; exact v.slots j hj)
  have hml' := hlo.length
  have hrun := runs_revoked (es := es) port
  refine ⟨{ q with «meta» := t' }, met', {
    call := ?_, rest := rfl, view := ?_
    room := fun met₀ read => by rw [hml', Library.ok_inj (read.symm.trans v.hmeta)] }⟩
  · unfold Queue.revoke_unspecified
    simp only [v.hmeta, bind_ok, hlo.call]
  · refine {
      hmeta := hlo.metas, hpay := v.hpay,
      len := by rw [List.length_map]; exact v.len, room := by rw [hml']; exact v.room,
      start := by rw [hml']; exact v.start, slots := fun j hj => ?_,
      layout := by rw [hrun]; exact v.layout, fitsP := v.fitsP, fitsM := by rw [hml']; exact v.fitsM }
    have hj' : j < es.length := by simpa using hj
    rw [hml', List.getElem_map, ← hml]
    exact hlo.after j hj' (Nat.zero_le _)

end UdpQueue
