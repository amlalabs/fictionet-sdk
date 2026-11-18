import SshRefines.Close

/-! # Retiring a channel

`retire_refines` (RFC 4254 section 5.3): once CLOSE went both ways, the
buffered data was read and any EOF delivered, the channel and its pending
requests are erased (`Admission.eraseKey`, `Admission.clearAt`), its number
becomes free, and the application is told. The channel's storage goes back
to the spare pool when the pool has room (`recycle`); the spare pool is not
part of the view.

The list lemmas: in a list whose keys are distinct, erasing the place of a
key is filtering that key out, and a search for any other key finds what it
found before. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_ssh

namespace SshRefines

open RingProofs View SlabProofs

variable {B N M A W : Type}

theorem filter_eq_eraseIdx {α : Type} (p : α → Bool) :
    ∀ (l : List α) (k : Nat) (hk : k < l.length), p l[k] = false →
      (∀ j (hj : j < l.length), j ≠ k → p l[j] = true) → l.filter p = l.eraseIdx k
  | [], _, hk, _, _ => by simp at hk
  | x :: l, 0, _, hp, others => by
    simp only [List.getElem_cons_zero] at hp
    simp only [List.filter_cons, hp, List.eraseIdx_cons_zero]
    apply List.filter_eq_self.mpr
    intro y mem
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem mem
    have := others (j + 1) (by simp; omega) (by omega)
    simpa using this
  | x :: l, k + 1, hk, hp, others => by
    simp only [List.getElem_cons_succ] at hp
    have px : p x = true := by
      have h0 := others 0 (by simp) (by omega); rw [List.getElem_cons_zero] at h0; exact h0
    simp only [List.filter_cons, px, ↓reduceIte, List.eraseIdx_cons_succ]
    rw [filter_eq_eraseIdx p l k (by simp at hk; omega) hp (fun j hj ne => by
      have h1 := others (j + 1) (by simp; omega) (by omega)
      rw [List.getElem_cons_succ] at h1; exact h1)]

theorem find?_eraseIdx_of_false {α : Type} (p : α → Bool) :
    ∀ (l : List α) (k : Nat) (hk : k < l.length), p l[k] = false →
      (l.eraseIdx k).find? p = l.find? p
  | [], _, hk, _ => by simp at hk
  | x :: l, 0, _, hp => by
    simp only [List.getElem_cons_zero] at hp
    simp [hp]
  | x :: l, k + 1, hk, hp => by
    simp only [List.getElem_cons_succ] at hp
    simp only [List.eraseIdx_cons_succ, List.find?_cons]
    rw [find?_eraseIdx_of_false p l k (by simp at hk; omega) hp]

theorem find?_eraseIdx_none {α : Type} (p : α → Bool) (l : List α) (k : Nat)
    (others : ∀ j (hj : j < l.length), j ≠ k → p l[j] = false) :
    (l.eraseIdx k).find? p = none := by
  apply List.find?_eq_none.mpr
  intro y mem
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem mem
  have hj' : j + 1 < l.length ∨ (j < l.length ∧ l.length ≤ k) := by
    rw [List.length_eraseIdx] at hj; split at hj <;> omega
  rw [List.getElem_eraseIdx]
  split
  · rw [others j (by omega) (by omega)]; simp
  · rw [others (j + 1) (by omega) (by omega)]; simp

/-- `push` onto a full ring refuses and leaves it. -/
theorem push_full {T : Type} (r : ring.Ring T) (xs : List T) (h : Holds r xs) (item : T)
    (full : r.slots.val.length ≤ xs.length) : ring.Ring.push r item = ok (false, r) := by
  have hl := h.1
  have ge : r.len ≥ alloc.vec.Vec.len r.slots := by
    have : (alloc.vec.Vec.len r.slots).val ≤ r.len.val := by simp; omega
    scalar_tac
  simp [ring.Ring.push, ge]

/-- `recycle ch` keeps `Wf` once `ch` left the channel slab: its cleared rings
join the spare pool when the pool has room. -/
theorem recycle_spec (bi : world.Bytes B) (wi : world.World W B N M) (ai : world.Accounts A B)
    (s : engine.Ssh B W A N M) (ch : engine.Channel B) (wf : Wf s)
    (rings : RingWf ch.buffered ∧ RingWf ch.requests_in ∧ RingWf ch.requests_out ∧
      ch.buffered.slots.val.length = s.settings.buffer_limit.val ∧
      ch.requests_in.slots.val.length = s.settings.request_limit.val) :
    ∃ sp, connection.Ssh.recycle bi wi ai s ch = ok { s with spare := sp } ∧
      Wf { s with spare := sp } := by
  obtain ⟨rb, rin, rout, lb, lin⟩ := rings
  obtain ⟨b, hb, hbh, hbl⟩ := clear_spec ch.buffered _ rb
  obtain ⟨qi, hqi, hqih, hqil⟩ := clear_spec ch.requests_in _ rin
  obtain ⟨qo, hqo, hqoh, hqol⟩ := clear_spec ch.requests_out _ rout
  let x : engine.Spare B := { buffered := b, requests_in := qi, requests_out := qo }
  have ready : SpareReady s.settings x :=
    ⟨ringWf_of_holds hbh, ringWf_of_holds hqih, ringWf_of_holds hqoh,
      ringList_of_holds hbh, ringList_of_holds hqih, ringList_of_holds hqoh,
      by rw [hbl, lb], by rw [hqil, lin]⟩
  by_cases room : (ringList s.spare).length < s.spare.slots.val.length
  · obtain ⟨sp, hpush, hheld, hlen⟩ := push_spec s.spare (ringList s.spare) wf.spare x room
    refine ⟨sp, by simp [connection.Ssh.recycle, hb, hqi, hqo, hpush, x], ?_⟩
    have slots : sp.slots.val.length = s.settings.channel_limit.val := by
      rw [hlen]; exact wf.spareSlots
    have spares : ∀ y ∈ ringList sp, SpareReady s.settings y := by
      intro y mem
      simp only [ringList_of_holds hheld, List.mem_append, List.mem_singleton] at mem
      rcases mem with old | rfl
      · exact wf.spares y old
      · exact ready
    exact { wf with
      spare := ringWf_of_holds hheld
      spareSlots := slots
      caps := wf.caps.keep rfl rfl rfl rfl rfl rfl rfl rfl
      spares := spares }
  · have full := push_full s.spare (ringList s.spare) wf.spare x (by omega)
    refine ⟨s.spare, by simp [connection.Ssh.recycle, hb, hqi, hqo, full, x], ?_⟩
    exact wf

/-- In the channel slab every channel's number differs from the one at
place `k`. -/
theorem ids_distinct {s : engine.Ssh B W A N M} (wf : Wf s) {ks : List Nat}
    (h : SlabHolds s.channels ks (slabList s.channels)) (k : Nat)
    (hk : k < (slabList s.channels).length) (hk' : k < ks.length) :
    ∀ j (hj : j < (slabList s.channels).length), j ≠ k →
      u32 (slabList s.channels)[j].id ≠ u32 (slabList s.channels)[k].id := by
  intro j hj ne same
  have hj' : j < ks.length := by rw [h.2.1]; exact hj
  have kj := wf.channelKeys _ _ (h.2.2.2.2.2.1 j hj hj').2
  have kk := wf.channelKeys _ _ (h.2.2.2.2.2.1 k hk hk').2
  have := u32_inj same
  rw [kj, kk] at this
  exact ne ((List.Nodup.getElem_inj_iff h.2.2.2.2.1).mp this)

/-- Removing the channel at place `k` of the slab keeps `Wf`. -/
theorem Wf.removed {s : engine.Ssh B W A N M} (wf : Wf s) {ks : List Nat}
    (h : SlabHolds s.channels ks (slabList s.channels)) {k : Nat} {o' : ring.Slab (engine.Channel B)}
    (h' : SlabHolds o' (ks.eraseIdx k) ((slabList s.channels).eraseIdx k))
    (slots : o'.slots.val.length = s.channels.slots.val.length) :
    Wf { s with channels := o' } := by
  have list : slabList o' = (slabList s.channels).eraseIdx k := slabList_of_holds h'
  refine { wf with
    channels := ⟨ks.eraseIdx k, by rw [list]; exact h'⟩
    channelSlots := by rw [slots]; exact wf.channelSlots
    channelKeys := fun key x held => ?_
    caps := wf.caps.keep rfl rfl rfl rfl rfl rfl rfl rfl
    disjoint := fun x mem o mo => wf.disjoint x (by
      rw [list] at mem; exact List.mem_of_mem_eraseIdx mem) o mo
    channelRings := fun x mem => wf.channelRings x (by
      rw [list] at mem; exact List.mem_of_mem_eraseIdx mem) }
  have item : slotItem o' key = some x := by simp [slotItem, held]
  obtain ⟨j, hj, hj', at_, ex⟩ := slotItem_some h' item
  rw [List.getElem_eraseIdx] at at_ ex
  have lens := h.2.1
  simp only [List.length_eraseIdx] at hj hj'
  split at at_
  · simp only [show j < k from by assumption, ↓reduceDIte] at ex
    have hjl : j < (slabList s.channels).length := by split at hj <;> omega
    rw [← ex, ← at_]
    exact wf.channelKeys _ _ (h.2.2.2.2.2.1 j hjl (by omega)).2
  · simp only [show ¬ j < k from by assumption, ↓reduceDIte] at ex
    have hjl : j + 1 < (slabList s.channels).length := by split at hj <;> omega
    rw [← ex, ← at_]
    exact wf.channelKeys _ _ (h.2.2.2.2.2.1 (j + 1) hjl (by omega)).2

/-- RFC 4254 section 5.3: a channel closed both ways, drained and with any EOF
delivered is erased with its pending requests, and its number is free. -/
theorem retire_refines (bi : world.Bytes B) (wi : world.World W B N M)
    (ai : world.Accounts A B) (m : Model B N M A) (c : SshSpec.Config) (valid : c.Valid)
    (s : engine.Ssh B W A N M) (a : SshSpec.State) (r : Rel m c s a) (id : Std.U32) :
    StepRefines bi wi ai m c (.Retire id) (.retire (u32 id)) s a := by
  have hv := r.view
  subst hv
  have wf := r.wf
  have ag := r.agrees
  have chv := channel_view (m := m) (c := c) wf id
  have no : (¬ (ringList s.notices).length < c.noticeLimit ∨
      ∀ ch, slotItem s.channels id.val = some ch →
        ¬ (ch.sent_close = true ∧ ch.received_close = true ∧ ringList ch.buffered = [] ∧
          (ch.received_eof = true → ch.eof_delivered = true))) →
      ¬ ∃ t, SshSpec.EngineStep c (view m c s) (.retire (u32 id)) t := by
    rintro h ⟨t, st⟩
    generalize hi : SshSpec.Input.retire (u32 id) = i at st
    cases st <;> try (exfalso; simp at hi; done)
    case retire ch room known closed drained eofFirst =>
      simp only [SshSpec.Input.retire.injEq] at hi
      rw [← hi, chv] at known
      obtain ⟨ch0, held, rfl⟩ := Option.map_eq_some_iff.mp known
      simp only [SshSpec.noticeRoom, view, List.length_map] at room
      simp only [channel, List.map_eq_nil_iff] at closed drained eofFirst
      rcases h with h | h
      · exact h room
      · exact h ch0 held ⟨closed.1, closed.2, drained, eofFirst⟩
  have room_eq := notice_room_spec bi wi ai c s wf ag
  have find := find_channel_eq bi wi ai s id
  by_cases room : (ringList s.notices).length < c.noticeLimit
  case neg =>
    exact not_taken (by simp [step.Ssh.step, step.Ssh.on_retire, room_eq, room]) (no (Or.inl room))
  generalize hs : slotItem s.channels id.val = item at find no chv
  cases item with
  | none =>
    simp only at find
    exact not_taken (by simp [step.Ssh.step, step.Ssh.on_retire, room_eq, room, find])
      (no (Or.inr fun _ e => by cases e))
  | some ch =>
    simp only at find
    have get := SlabProofs.get_spec s.channels (UScalar.cast .Usize id)
    rw [cast_usize_val, hs] at get
    obtain ⟨ks, hks⟩ := wf.channels
    obtain ⟨k, hk, hk', at_, ex⟩ := slotItem_some hks hs
    have mem : ch ∈ slabList s.channels := ex ▸ List.getElem_mem hk
    have rings := wf.channelRings ch mem
    have empty := is_empty_spec ch.buffered (ringList ch.buffered) rings.1
    by_cases ok : ch.sent_close = true ∧ ch.received_close = true ∧ ringList ch.buffered = [] ∧
        (ch.received_eof = true → ch.eof_delivered = true)
    case neg =>
      have noStep := no (Or.inr fun ch' e => by cases e; exact ok)
      refine not_taken ?_ noStep
      cases hsc : ch.sent_close <;> cases hrc : ch.received_close <;>
        cases hre : ch.received_eof <;> cases hed : ch.eof_delivered <;>
        by_cases he : ringList ch.buffered = [] <;>
        first
          | (simp [step.Ssh.step, step.Ssh.on_retire, room_eq, room, find, get, hsc, hrc, hre, hed,
              empty, he]; done)
          | exact absurd ⟨hsc, hrc, he, by simp [hre, hed]⟩ ok
    obtain ⟨hsc, hrc, he, eofFirst⟩ := ok
    obtain ⟨o', hrem, _, hrest⟩ := remove_spec hks (UScalar.cast .Usize id)
    rw [cast_usize_val, hs] at hrem
    obtain ⟨h', slotsLen, _⟩ := hrest k hk' (by rw [cast_usize_val]; exact at_)
    have wfo := Wf.removed wf hks h' slotsLen
    obtain ⟨sp, hrec, wfr⟩ := recycle_spec bi wi ai { s with channels := o' } ch wfo rings
    have fits : (ringList s.notices).length < s.notices.slots.val.length := by
      have := wf.caps.notices; rw [← ag.noticeLimit] at this; omega
    obtain ⟨r', hpush, hheld, hlen'⟩ := push_spec s.notices (ringList s.notices) wf.notices
      (types.Notice.Closed id) fits
    refine taken (s' := { s with channels := o', spare := sp, notices := r' }) (obs := .None) r
      (by cases hre : ch.received_eof
          · simp [step.Ssh.step, step.Ssh.on_retire, room_eq, room, find, get, hsc, hrc, empty, he,
              hre, hrem, hrec, hpush]
          · simp [step.Ssh.step, step.Ssh.on_retire, room_eq, room, find, get, hsc, hrc, empty, he,
              hre, eofFirst hre, hrem, hrec, hpush])
      { wfr with notices := ringWf_of_holds hheld,
                 caps := wf.caps.keep rfl rfl hlen' rfl rfl rfl rfl rfl } rfl rfl ?_
    have chId : (channel m ch).localId = u32 id := by
      have key := wf.channelKeys _ _ (hks.2.2.2.2.2.1 k hk hk').2
      rw [at_, ex] at key
      apply UInt32.toNat_inj.mp
      simp only [channel, u32_toNat', key]
    have known : SshSpec.channel (view m c s) (channel m ch).localId = some (channel m ch) := by
      rw [chId, chv]; rfl
    have distinct := ids_distinct wf hks k hk hk'
    rw [ex] at distinct
    have idEq : u32 ch.id = u32 id := chId
    have list : slabList o' = (slabList s.channels).eraseIdx k := slabList_of_holds h'
    have chans : (slabList o').map (channel m) =
        Admission.eraseKey SshSpec.Channel.localId (u32 id) ((slabList s.channels).map (channel m)) := by
      unfold Admission.eraseKey
      rw [list, List.filter_map]
      congr 1
      symm
      apply filter_eq_eraseIdx _ _ k hk
      · simp [Function.comp, channel, ex, idEq]
      · intro j hj ne
        simp only [Function.comp, channel, bne_iff_ne, ne_eq]
        rw [← idEq]; exact distinct j hj ne
    have reqs : ∀ (f : engine.Channel B → ring.Ring (engine.PendingRequest B)) (n : UInt32),
        (match ((slabList s.channels).eraseIdx k).find? (fun x => u32 x.id == n) with
          | some x => (ringList (f x)).map (pendingRequest m)
          | none => []) =
        Admission.clearAt [] (fun n => match (slabList s.channels).find? (fun x => u32 x.id == n) with
          | some x => (ringList (f x)).map (pendingRequest m)
          | none => []) (u32 id) n := by
      intro f n
      unfold Admission.clearAt
      by_cases e : n = u32 id
      · simp only [e, ↓reduceIte]
        rw [find?_eraseIdx_none _ _ k (fun j hj ne => by
          simp only [← idEq]; exact decide_eq_false (distinct j hj ne))]
      · simp only [e, ↓reduceIte]
        rw [find?_eraseIdx_of_false _ _ k hk (by
          simp only [ex, idEq]; exact decide_eq_false (fun h => e h.symm))]
    have after : view m c { s with channels := o', spare := sp, notices := r' } =
        { view m c s with
          channels := Admission.eraseKey SshSpec.Channel.localId (u32 id) (view m c s).channels
          requestsIn := Admission.clearAt [] (view m c s).requestsIn (u32 id)
          requestsOut := Admission.clearAt [] (view m c s).requestsOut (u32 id)
          notices := (view m c s).notices ++ [.closed (u32 id)] } := by
      have e : view m c { s with channels := o', spare := sp, notices := r' } =
          { view m c s with
            channels := (slabList o').map (channel m)
            requestsIn := requestsIn m (slabList o')
            requestsOut := requestsOut m (slabList o')
            notices := (ringList r').map (notice m c) } := rfl
      rw [e, chans, ringList_of_holds hheld, list]
      simp only [List.map_append, List.map_cons, List.map_nil]
      congr 1
      · funext n; exact reqs (·.requests_in) n
      · funext n; exact reqs (·.requests_out) n
    have st := SshSpec.Transition.step _ (.retire (channel m ch).localId) _ valid
      (SshSpec.EngineStep.retire (view m c s) (channel m ch)
        (by simpa [SshSpec.noticeRoom, view] using room) known ⟨hsc, hrc⟩
        (by simp [channel, he]) eofFirst)
    rw [after]
    simp only [SshSpec.observe] at st
    exact chId ▸ st

end SshRefines

#print axioms SshRefines.retire_refines
