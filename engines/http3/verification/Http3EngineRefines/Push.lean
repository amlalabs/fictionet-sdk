import Http3EngineRefines.Settings
import Http3EngineRefines.Goaway

/-! # MAX_PUSH_ID sent, and the pushes a CANCEL_PUSH names

Both sides of `prepare_live` for `increasePush` (`CoreStep.increasePush`,
`CanIncreasePush`, RFC 9114 sections 4.6 and 7.2.7), and of the CANCEL_PUSH
frame on the peer's control stream after SETTINGS (`controlFrame`, RFC 9114
section 7.2.3).

A client holds every permission it granted (`Core.pushPermissions`: the push
IDs below its grant), so `CanIncreasePush`'s count of remembered permissions
is the new maximum plus one (`canIncrease_iff`), and no allowed push ID reads
as discarded. A CANCEL_PUSH for an allowed push ID makes or updates the
push's row in the engine's push table (`putPush` with `cancelled`); the
table has room because its push IDs are distinct and below the grant
(`push_room`). A server promises no push (`Unfilled.pushCount`), so every
CANCEL_PUSH it takes is H3_ID_ERROR. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_http3 (Http3)
open Http3Engine.Interface

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 4000000

namespace Http3EngineRefines

variable {ROWS LOWER UPPER : Usize} {c : Http3Engine.Config} {s : Engine ROWS LOWER UPPER}
  {a : Http3Engine.Connection}

/-! ## The push table -/

theorem lookupPush_cons (p : U64 × fictionet_engine_http3.Push) (ps : PushEntries) (id : Nat) :
    lookupPush (p :: ps) id = if p.1.val = id then some (pushRow p.2) else lookupPush ps id := by
  unfold lookupPush
  by_cases hp : p.1.val = id <;> simp [List.find?_cons, hp]

/-- A new push after the others. -/
theorem lookupPush_append (ps : PushEntries) (w : U64) (v : fictionet_engine_http3.Push)
    (hw : w.val ∉ ps.map (·.1.val)) (id : Nat) :
    lookupPush (ps ++ [(w, v)]) id = if id = w.val then some (pushRow v) else lookupPush ps id := by
  induction ps with
  | nil =>
    simp only [List.nil_append, lookupPush_cons]
    by_cases hid : id = w.val
    · simp [hid]
    · simp [hid, Ne.symm hid, lookupPush]
  | cons p rest ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at hw
    simp only [List.cons_append, lookupPush_cons]
    rw [ih hw.2]
    by_cases hp : p.1.val = id
    · have hne : id ≠ w.val := by rw [← hp]; exact fun e => hw.1 e.symm
      simp [hp, hne]
    · simp [hp]

/-- One push's value replaced. -/
theorem lookupPush_set (ps : PushEntries) (k : Nat) (hk : k < ps.length) (v : fictionet_engine_http3.Push)
    (hnd : (ps.map (·.1.val)).Nodup) (id : Nat) :
    lookupPush (ps.set k (ps[k].1, v)) id = if id = ps[k].1.val then some (pushRow v) else lookupPush ps id := by
  induction ps generalizing k with
  | nil => simp at hk
  | cons p rest ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    cases k with
    | zero =>
      simp only [List.set_cons_zero, List.getElem_cons_zero, lookupPush_cons]
      by_cases hid : id = p.1.val
      · simp [hid]
      · simp [hid, Ne.symm hid]
    | succ k =>
      simp only [List.set_cons_succ, List.getElem_cons_succ, lookupPush_cons]
      have hk' : k < rest.length := by simpa using hk
      rw [ih k hk' hnd.2]
      by_cases hp : p.1.val = id
      · have hne : id ≠ rest[k].1.val := by
          intro e
          apply hnd.1
          rw [List.mem_map]
          exact ⟨rest[k], List.getElem_mem hk', by rw [← e, ← hp]⟩
        simp [hp, hne]
      · simp [hp]

theorem map_fst_set (ps : PushEntries) (k : Nat) (hk : k < ps.length) (v : fictionet_engine_http3.Push) :
    (ps.set k (ps[k].1, v)).map (·.1.val) = ps.map (·.1.val) := by
  apply List.ext_getElem (by simp)
  intro n h1 h2
  simp only [List.getElem_map, List.getElem_set]
  split
  · rename_i e; subst e; rfl
  · rfl

/-- A push ID in the table names a push. -/
theorem lookupPush_mem {ps : PushEntries} {id : Nat} (hm : id ∈ ps.map (·.1.val)) :
    ∃ p, lookupPush ps id = some p := by
  unfold lookupPush
  obtain ⟨q, hq, hqi⟩ := List.mem_map.mp hm
  have hs : (ps.find? fun p => p.1.val == id).isSome := by
    rw [List.find?_isSome]; exact ⟨q, hq, by simp [hqi]⟩
  obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp hs
  exact ⟨pushRow r.2, by rw [hr]; rfl⟩

/-- The push a push ID names, found in the table. -/
theorem find_push (h : Core c s a) (w : U64) :
    ∃ ps o, Http3Rows.Holds s.pushes ps ∧ a.pushIds = ps.map (·.1.val) ∧
      (ps.map (·.1.val)).Nodup ∧ (∀ id, a.pushes id = lookupPush ps id) ∧
      fictionet_engine_http3.rows.Rows.find fictionet_engine_http3.Push.Insts.CoreMarkerCopy s.pushes w = ok o ∧
      match o with
      | none => a.pushes w.val = none ∧ w.val ∉ a.pushIds
      | some at_ => ∃ hk : at_.val < ps.length, ps[at_.val].1 = w ∧
          a.pushes w.val = some (pushRow ps[at_.val].2) := by
  obtain ⟨ps, hps, hnd, hids, hst⟩ := h.pushesHeld
  obtain ⟨o, ho, hov⟩ := Http3Rows.find_spec _ s.pushes ps hps w
  refine ⟨ps, o, hps, hids, hnd, hst, ho, ?_⟩
  have hp : (fun p : U64 × fictionet_engine_http3.Push => p.1 == w) =
      (fun p => p.1.val == w.val) := by
    funext p; rw [Bool.eq_iff_iff]; simp only [beq_iff_eq]; exact u64_eq _ _
  rw [hp] at hov
  cases o with
  | none =>
    simp only [Option.map_none] at hov
    have hn := (List.findIdx?_eq_none_iff).mp hov.symm
    refine ⟨?_, ?_⟩
    · rw [hst, lookupPush, List.find?_eq_none.mpr (fun p hp => by simpa using hn p hp)]; rfl
    · rw [hids, List.mem_map]
      rintro ⟨p, hp, hpw⟩
      have := hn p hp
      simp [hpw] at this
  | some k =>
    simp only [Option.map_some] at hov
    obtain ⟨hk, hkp, hbefore⟩ := (List.findIdx?_eq_some_iff_getElem).mp hov.symm
    have hw : ps[k.val].1 = w := by rw [u64_eq]; simpa using hkp
    refine ⟨hk, hw, ?_⟩
    rw [hst, lookupPush]
    have hf : ps.find? (fun p => p.1.val == w.val) = some ps[k.val] := by
      rw [List.find?_eq_some_iff_getElem]
      exact ⟨by simpa using hkp, k.val, hk, rfl, fun j hj => by simpa using hbefore j hj⟩
    rw [hf]; rfl

/-- One more push below the grant and not yet remembered fits the table:
the pushes are distinct push IDs below the grant, the grant is at most what
a client may remember, and the table holds that many (`Fits.pushes`). -/
theorem push_room (h : Core c s a) {ps : PushEntries} (hids : a.pushIds = ps.map (·.1.val))
    (hnd : (ps.map (·.1.val)).Nodup) (hst : ∀ id, a.pushes id = lookupPush ps id) {w : Nat}
    (hw : w < Http3Engine.grantedPushes a) (hn : w ∉ a.pushIds) : ps.length < ROWS.val := by
  have sub : (w :: ps.map (·.1.val)) ⊆ List.range (Http3Engine.grantedPushes a) := by
    intro id hid
    rw [List.mem_range]
    rcases List.mem_cons.mp hid with e | hm
    · rw [e]; exact hw
    · obtain ⟨p, hp⟩ := lookupPush_mem hm
      rw [← hst] at hp
      exact (h.pushRecords id p hp).2.2
  have nd : (w :: ps.map (·.1.val)).Nodup := List.nodup_cons.mpr ⟨by rw [← hids]; exact hn, hnd⟩
  have hle := (nd.subperm sub).length_le
  simp only [List.length_cons, List.length_map, List.length_range] at hle
  have hg := h.pushGrant
  have hf := h.fits.pushes
  rw [h.config.rememberedPushes] at hg
  omega

/-! ## MAX_PUSH_ID -/

/-- The grant after a maximum no smaller than the last. -/
theorem grant_le (hmono : ∀ old, a.sentMaximumPush = some old → old ≤ push) :
    Http3Engine.grantedPushes a ≤ push + 1 := by
  unfold Http3Engine.grantedPushes
  cases hs : a.sentMaximumPush with
  | none => simp
  | some old => have := hmono old hs; simp; omega

/-- `CanIncreasePush` for a related state: the permissions are the push IDs
below the grant, so their count after the increase is the new maximum plus
one. -/
theorem canIncrease_iff (h : Core c s a) (push : Nat) :
    Http3Engine.CanIncreasePush c a push ↔ c.role = .client ∧ a.localControl ≠ none ∧
      Http3Engine.VarInt push ∧ push < c.maximumRememberedPushes ∧
      ∀ old, a.sentMaximumPush = some old → old ≤ push := by
  unfold Http3Engine.CanIncreasePush
  rw [h.pushPermissions, List.length_range]
  constructor
  · rintro ⟨hc, hl, hv, hcount, hmono⟩
    exact ⟨hc, hl, hv, by omega, hmono⟩
  · rintro ⟨hc, hl, hv, hlt, hmono⟩
    have := grant_le hmono
    exact ⟨hc, hl, hv, by omega, hmono⟩

/-- The state `increasePush` queues MAX_PUSH_ID on: the new maximum and the
permissions it grants. -/
def increased (a : Http3Engine.Connection) (push : Nat) : Http3Engine.Connection :=
  { a with
    sentMaximumPush := some push
    pushPermissions := a.pushPermissions ++
      List.range' (Http3Engine.grantedPushes a) (push + 1 - Http3Engine.grantedPushes a) }

theorem increasePush_eq (a : Http3Engine.Connection) (ctl push : Nat) (hl : a.localControl = some ctl) :
    Http3Engine.increasePush a push = Http3Engine.emit (increased a push) [.frame ctl (.maxPushId push)] [] := by
  simp only [Http3Engine.increasePush, increased, hl, Option.getD_some]

/-- MAX_PUSH_ID is mandatory and notifies nothing. -/
theorem increase_charges (a : Http3Engine.Connection) (ctl push : Nat) (hl : a.localControl = some ctl) :
    let n := Http3Engine.increasePush a push
    Output.applicationCharge n.lower = Output.applicationCharge a.lower ∧
    Output.mandatoryCharge n.lower + Output.deferred n = Output.mandatoryCharge a.lower + Output.deferred a + 2 ∧
    (n.upper.map Output.upper).sum = (a.upper.map Output.upper).sum ∧
    n.qpack = a.qpack ∧ n.deferredControl = a.deferredControl ∧ n.closed = a.closed ∧
    Output.applicationItems n.lower = Output.applicationItems a.lower ∧ n.upper.length = a.upper.length := by
  intro n
  have e : n = Http3Engine.emit (increased a push) [.frame ctl (.maxPushId push)] [] :=
    increasePush_eq a ctl push hl
  have hd : Output.deferred n = Output.deferred a := by rw [e, deferred_emit]; rfl
  rw [hd, e]
  simp only [Http3Engine.emit, List.append_nil, increased]
  refine ⟨?_, ?_, by trivial, by trivial, by trivial, by trivial, ?_, by trivial⟩
  · rw [app_snoc]; simp [Output.Mandatory]
  · rw [man_snoc]
    simp [Output.Mandatory, Output.lower, Output.frame]
    omega
  · rw [items_snoc]; simp [Output.Mandatory]

/-- The state after MAX_PUSH_ID is queued. -/
theorem increase_command (h : Core c s a) (ctl push : U64) (hctl : s.local_control = some ctl)
    (grow : Http3Engine.grantedPushes a ≤ push.val + 1) (room : push.val < c.maximumRememberedPushes)
    (fit : Output.Bounded (capacity s.config) (Http3Engine.increasePush a push.val)) :
    ∃ s1, Http3.command { s with sent_maximum_push := some push } (.MaxPushId ctl push) = ok s1 ∧
      s1.config = s.config ∧ Core c s1 (Http3Engine.increasePush a push.val) := by
  have hl : a.localControl = some ctl.val := by rw [h.localControl, hctl]; rfl
  have e : Http3Engine.increasePush a push.val =
      Http3Engine.emit (increased a push.val) [lower c (.MaxPushId ctl push)] [] :=
    increasePush_eq a ctl.val push.val hl
  rw [e] at fit ⊢
  have hk : Http3Engine.grantedPushes a + (push.val + 1 - Http3Engine.grantedPushes a) = push.val + 1 := by
    omega
  have hg : Http3Engine.grantedPushes (increased a push.val) = push.val + 1 := by
    simp [Http3Engine.grantedPushes, increased]
  have h1 : Core c { s with sent_maximum_push := some push } (increased a push.val) :=
    { h with
      sentMaximumPush := rfl
      pushPermissions := by
        rw [hg]
        show a.pushPermissions ++ _ = _
        rw [h.pushPermissions, List.range'_eq_map_range, ← List.range_add, hk]
      pushGrant := by rw [hg]; omega
      pushRecords := fun id p hp => by
        obtain ⟨r1, r2, r3⟩ := h.pushRecords id p hp
        refine ⟨r1, r2, ?_⟩
        rw [hg]
        omega
      unfilled := by unfilled_of h.unfilled }
  exact command_core h1 _ ⟨fit.1, fit.2.1, fit.2.2.2.2.1⟩ (fun _ => rfl)

/-- A valid MAX_PUSH_ID: the plan's charge is the successor's, and its
commit is related to the successor. -/
theorem increase_to (h : Rel c s a) (closed : a.closed = false) (push ctl : U64)
    (ready : Http3Engine.InputReady c a (.increasePush push.val))
    (hctl : s.local_control = some ctl) (valid : Http3Engine.CanIncreasePush c a push.val) :
    ∃ ch, Http3.plus_mandatory s 2#u64 = ok ch ∧
      PreparedTo c s a (.increasePush push.val) (.IncreasePush ctl push, ch)
        (Http3Engine.increasePush a push.val) := by
  have hl : a.localControl = some ctl.val := by rw [h.localControl, hctl]; rfl
  obtain ⟨_, _, _, hlt, hmono⟩ := (canIncrease_iff h.toCore push.val).mp valid
  obtain ⟨ch, hch, hA, hM, hU⟩ := plus_mandatory_spec h 2#u64 (by simp)
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8⟩ := increase_charges a ctl.val push.val hl
  refine ⟨ch, hch, some_to h closed ready (.increasePush a push.val valid)
    (Or.inl (by rw [g6]; exact closed)) ⟨?_, ?_, ?_, quiet_of h.toCore g5 g4, ?_, ?_⟩ fun b => ?_⟩
  · rw [g1, hA.1]; exact h.application
  · rw [g2, hM, h.mandatory]; simp
  · rw [g3, hU.1]; exact h.upperCharge
  · rw [g7, hA.2]; exact h.applicationItems
  · rw [g8, hU.2]; exact h.upperItems
  · obtain ⟨s1, hs1, hc1, h1⟩ := increase_command h.toCore ctl push hctl (grant_le hmono) hlt b
    exact ⟨s1, by simp only [Http3.commit]; exact hs1, hc1, h1⟩

/-- Both sides of `prepare_live` for `increasePush`. Every plan names the
spec's successor. -/
theorem live_increase_push (h : Rel c s a) (closed : a.closed = false) (push : U64)
    (ready : Http3Engine.InputReady c a (.increasePush push.val)) :
    ∃ o, Http3.prepare_live s (.IncreasePush push) = ok o ∧ Prepared c s a (.increasePush push.val) o ∧
      ∀ p, o = some p → PreparedTo c s a (.increasePush push.val) p (Http3Engine.increasePush a push.val) := by
  have iff := canIncrease_iff h.toCore push.val
  have no : ¬ Http3Engine.CanIncreasePush c a push.val →
      ∃ o, (ok none : Result (Option (fictionet_engine_http3.Transition × fictionet_engine_http3.Charge))) = ok o ∧
        Prepared c s a (.increasePush push.val) o ∧
        ∀ p, o = some p → PreparedTo c s a (.increasePush push.val) p (Http3Engine.increasePush a push.val) :=
    fun hn => ⟨none, rfl, none_of (fun a' hc => by cases hc with | increasePush _ valid => exact hn valid)
      (by simp) (by simp), fun _ e => by cases e⟩
  simp only [Http3.prepare_live, Http3.prepare_increase_push, is_server_spec h.toCore, bind_ok]
  by_cases server : c.role = .server
  · simp only [server, decide_true, ↓reduceIte]
    exact no fun v => by rw [(iff.mp v).1] at server; cases server
  have client : c.role = .client := by
    cases hr : c.role
    · rfl
    · exact absurd hr server
  simp only [server, decide_false, Bool.false_eq_true, ↓reduceIte]
  cases hctl : s.local_control with
  | none =>
    have hl : a.localControl = none := by rw [h.localControl, hctl]; rfl
    exact no fun v => (iff.mp v).2.1 hl
  | some ctl =>
  have hl : a.localControl = some ctl.val := by rw [h.localControl, hctl]; rfl
  have hmax : c.maximumRememberedPushes = s.config.maximum_remembered_pushes.val := h.config.rememberedPushes
  -- the decision, whichever maximum was sent before
  have go : ∀ shrinks : Bool, (shrinks = true ↔ ∃ old, a.sentMaximumPush = some old ∧ push.val < old) →
      ∃ o, (if ((decide (push > fictionet_engine_http3.VARINT_MAX) || shrinks) ||
            decide (push ≥ s.config.maximum_remembered_pushes)) = true then ok none
          else do
            let c ← Http3.plus_mandatory s 2#u64
            ok (some (fictionet_engine_http3.Transition.IncreasePush ctl push, c))) = ok o ∧
        Prepared c s a (.increasePush push.val) o ∧
        ∀ p, o = some p → PreparedTo c s a (.increasePush push.val) p (Http3Engine.increasePush a push.val) := by
    intro shrinks hs
    by_cases valid : Http3Engine.CanIncreasePush c a push.val
    · obtain ⟨_, _, hv, hlt, hmono⟩ := iff.mp valid
      have hbad : ((decide (push > fictionet_engine_http3.VARINT_MAX) || shrinks) ||
          decide (push ≥ s.config.maximum_remembered_pushes)) = false := by
        have h1 : ¬ push > fictionet_engine_http3.VARINT_MAX := fun e => by
          have := (varint_le push).mpr hv
          exact absurd this (by simpa using e)
        have h2 : shrinks = false := by
          rw [Bool.eq_false_iff]; intro e
          obtain ⟨old, hold, hlt'⟩ := hs.mp e
          have := hmono old hold; omega
        have h3 : ¬ push ≥ s.config.maximum_remembered_pushes := fun e => by
          have := (u64_le _ _).mp e; omega
        simp [h1, h2, h3]
      rw [hbad]
      simp only [Bool.false_eq_true, ↓reduceIte]
      obtain ⟨ch, hch, pt⟩ := increase_to h closed push ctl ready hctl valid
      exact ⟨some (.IncreasePush ctl push, ch), by rw [hch, bind_ok], pt.prepared, fun q hq => by cases hq; exact pt⟩
    · have hbad : ((decide (push > fictionet_engine_http3.VARINT_MAX) || shrinks) ||
          decide (push ≥ s.config.maximum_remembered_pushes)) = true := by
        by_contra hn
        apply valid
        rw [iff]
        simp only [Bool.not_eq_true, Bool.or_eq_false_iff, decide_eq_false_iff_not] at hn
        obtain ⟨⟨h1, h2⟩, h3⟩ := hn
        refine ⟨client, by rw [hl]; simp, (varint_le push).mp (by simpa using h1), ?_, fun old hold => ?_⟩
        · have := (u64_le _ _).not.mp h3; omega
        · by_contra hlt
          have := hs.mpr ⟨old, hold, by omega⟩
          rw [h2] at this; cases this
      rw [hbad]
      exact no valid
  cases hm : s.sent_maximum_push with
  | none =>
    have ha : a.sentMaximumPush = none := by rw [h.sentMaximumPush, hm]; rfl
    have hs0 : { s with sent_maximum_push := none } = s := by rw [← hm]
    simp only [bind_ok, hs0]
    exact go false (by simp [ha])
  | some old =>
    have ha : a.sentMaximumPush = some old.val := by rw [h.sentMaximumPush, hm]; rfl
    have hs0 : { s with sent_maximum_push := some old } = s := by rw [← hm]
    simp only [bind_ok, hs0]
    exact go (decide (push < old)) (by simp [ha, u64_lt])

/-! ## CANCEL_PUSH -/

/-- A server promises no push, so a CANCEL_PUSH after SETTINGS is
H3_ID_ERROR whatever MAX_PUSH_ID it took. -/
theorem server_cancel_push (h : Core c s a) (server : c.role = .server) {w : Nat}
    {r : Http3Engine.Stream} {push d : _} (seen : r.settingsSeen = true) :
    Http3Engine.controlFrame c a w r (.cancelPush push) d = Http3Engine.connectionError a (error .Id) := by
  have hc := h.unfilled.pushCount
  unfold Http3Engine.controlFrame
  simp only [seen, hc, server, ↓reduceIte, error]
  split_ifs <;> simp_all

/-- What a client's CANCEL_PUSH for an allowed push ID does: the push is
remembered as cancelled, first seen now when new. It has no stream, so no
stream is cancelled. -/
theorem client_cancel_push (h : Core c s a) (client : c.role = .client) {w : Nat}
    {r : Http3Engine.Stream} {push : Nat} {d : Bool} (seen : r.settingsSeen = true)
    (hv : Http3Engine.VarInt push) {m : Nat} (ha : a.sentMaximumPush = some m) (hle : push ≤ m) :
    Http3Engine.controlFrame c a w r (.cancelPush push) d =
      Http3Engine.putPush a push { (a.pushes push).getD { firstSeen := a.now } with cancelled := true } := by
  have hgr : push < Http3Engine.grantedPushes a := by simp [Http3Engine.grantedPushes, ha]; omega
  have hdisc : ¬ Http3Engine.DiscardedPush a push := fun ⟨_, hn⟩ =>
    hn (by rw [h.pushPermissions, List.mem_range]; exact hgr)
  have hstream : ((a.pushes push).getD { firstSeen := a.now }).stream = none := by
    cases hp : a.pushes push with
    | none => rfl
    | some p => obtain ⟨v, rfl⟩ := pushes_row h hp; rfl
  have hc : c.role ≠ .server := by rw [client]; simp
  unfold Http3Engine.controlFrame
  simp [seen, client, ha, hle, hv, hdisc, hstream]

/-- `Core` after a client remembers a push as cancelled. -/
theorem cancelled_core (h : Core c s a) (client : c.role = .client) {push : U64}
    (hgr : push.val < Http3Engine.grantedPushes a) (p1 : fictionet_engine_http3.rows.Rows fictionet_engine_http3.Push ROWS)
    (ps' : PushEntries) (hp1 : Http3Rows.Holds p1 ps') (hnd : (ps'.map (·.1.val)).Nodup)
    (hids : (Http3Engine.putPush a push.val
      { (a.pushes push.val).getD { firstSeen := a.now } with cancelled := true }).pushIds = ps'.map (·.1.val))
    (hst : ∀ id, (Http3Engine.putPush a push.val
      { (a.pushes push.val).getD { firstSeen := a.now } with cancelled := true }).pushes id = lookupPush ps' id) :
    Core c { s with pushes := p1 }
      (Http3Engine.putPush a push.val { (a.pushes push.val).getD { firstSeen := a.now } with cancelled := true }) :=
  { h with
    pushesHeld := ⟨ps', hp1, hnd, hids, hst⟩
    pushRecords := fun id p hp => by
      simp only [Http3Engine.putPush] at hp
      split_ifs at hp with hid
      · cases hp; exact ⟨client, rfl, by rw [hid]; exact hgr⟩
      · exact h.pushRecords id p hp
    unfilled := by unfilled_of h.unfilled }

/-- CANCEL_PUSH on the control stream after SETTINGS. -/
theorem cancel_push_prepared {w : Nat} {r : Http3Engine.Stream} {push : U64} {v : Http3Engine.Frame}
    {d x rp : Bool} (h : Rel c s a) (closed : a.closed = false)
    (ready : Http3Engine.InputReady c a (.frame w v d x rp))
    (hf : FrameRel (.CancelPush push) v) (found : a.streams w = some r)
    (source : Http3Engine.FramedSource r)
    (he : Http3Engine.receiveFrame c a w v d x rp = Http3Engine.controlFrame c a w r v d)
    (seen : r.settingsSeen = true) :
    ∃ p, Http3.cancel_push s push = ok p ∧
      PreparedTo c s a (.frame w v d x rp) p (Http3Engine.receiveFrame c a w v d x rp) := by
  have cstep := frame_step (c := c) d x rp hf found source
  obtain ⟨rfl, hv⟩ := hf
  rw [he] at cstep ⊢
  unfold Http3.cancel_push
  rw [is_server_spec h.toCore, bind_ok]
  by_cases server : c.role = .server
  · rw [server_cancel_push h.toCore server seen] at cstep ⊢
    obtain ⟨p, hp, hpre⟩ := error_to h closed ready .Id cstep
    exact ⟨p, by simpa [server] using hp, hpre⟩
  have client : c.role = .client := by
    cases hr : c.role
    · rfl
    · exact absurd hr server
  simp only [server, decide_false, Bool.false_eq_true, ↓reduceIte]
  -- no MAX_PUSH_ID allows the push ID
  have refuse : (¬ ∃ m, a.sentMaximumPush = some m ∧ push.val ≤ m) →
      ∃ p, Http3.error s .Id = ok p ∧
        PreparedTo c s a (.frame w (.cancelPush push.val) d x rp) p
          (Http3Engine.controlFrame c a w r (.cancelPush push.val) d) := by
    intro hn
    have e : Http3Engine.controlFrame c a w r (.cancelPush push.val) d =
        Http3Engine.connectionError a (error .Id) := by
      unfold Http3Engine.controlFrame
      have hc : c.role ≠ .server := by rw [client]; simp
      simp only [seen, hc, ↓reduceIte, error]
      split_ifs <;> simp_all
    rw [e] at cstep ⊢
    exact error_to h closed ready .Id cstep
  cases hm : s.sent_maximum_push with
  | none =>
    have ha : a.sentMaximumPush = none := by rw [h.sentMaximumPush, hm]; rfl
    have hs0 : { s with sent_maximum_push := none } = s := by rw [← hm]
    obtain ⟨p, hp, hpre⟩ := refuse (by simp [ha])
    exact ⟨p, by simp only [bind_ok, Bool.false_eq_true, ↓reduceIte, hs0]; exact hp, hpre⟩
  | some m =>
  have ha : a.sentMaximumPush = some m.val := by rw [h.sentMaximumPush, hm]; rfl
  have hs0 : { s with sent_maximum_push := some m } = s := by rw [← hm]
  by_cases hle : push ≤ m
  swap
  · obtain ⟨p, hp, hpre⟩ := refuse (by
      rintro ⟨n, hn, hpn⟩
      rw [ha] at hn; cases hn
      exact hle ((u64_le _ _).mpr hpn))
    exact ⟨p, by simp only [bind_ok, hle, decide_false, Bool.false_eq_true, ↓reduceIte, hs0]; exact hp, hpre⟩
  have hle' : push.val ≤ m.val := (u64_le _ _).mp hle
  have hgr : push.val < Http3Engine.grantedPushes a := by simp [Http3Engine.grantedPushes, ha]; omega
  rw [client_cancel_push h.toCore client seen hv ha hle'] at cstep ⊢
  obtain ⟨ps, o, hps, hids, hnd, hst, ho, hmo⟩ := find_push h.toCore push
  refine ⟨(.PushCancelled o push, s.charge), by simp [hle, ho],
    some_to h closed ready cstep (Or.inl closed) (charge_same h.toCore rfl rfl rfl rfl) fun _ => ?_⟩
  cases o with
  | some k =>
    obtain ⟨hk, hkw, hpk⟩ := hmo
    obtain ⟨p1, hp1, hph1⟩ := Http3Rows.set_spec fictionet_engine_http3.Push.Insts.CoreMarkerCopy s.pushes ps hps k hk
      { ps[k.val].2 with cancelled := true }
    have hmem : push.val ∈ a.pushIds := by
      rw [hids, List.mem_map]; exact ⟨ps[k.val], List.getElem_mem hk, by rw [hkw]⟩
    refine ⟨{ s with pushes := p1 }, ?_, rfl, cancelled_core h.toCore client hgr p1 _ hph1
      (by rw [map_fst_set]; exact hnd) (by
        rw [map_fst_set]
        show (if push.val ∈ a.pushIds then a.pushIds else a.pushIds ++ [push.val]) = _
        simp only [hmem, ↓reduceIte]; exact hids) ?_⟩
    · simp only [Http3.commit, Http3.cancel_remembered, Http3Rows.get_spec fictionet_engine_http3.Push.Insts.CoreMarkerCopy s.pushes ps hps k hk, bind_ok, hp1]
    · intro id
      rw [lookupPush_set ps k.val hk _ hnd id, hkw, hpk]
      simp only [Http3Engine.putPush, Option.getD_some]
      split_ifs with hid
      · rfl
      · exact hst id
  | none =>
    obtain ⟨hnone, hnin⟩ := hmo
    have room := push_room h.toCore hids hnd hst hgr hnin
    have hnin' : push.val ∉ ps.map (·.1.val) := by rw [← hids]; exact hnin
    obtain ⟨p1, hp1, hph1⟩ := Http3Rows.push_spec fictionet_engine_http3.Push.Insts.CoreMarkerCopy s.pushes ps hps push
      { cancelled := true, first_seen := s.now } room hnin'
    refine ⟨{ s with pushes := p1 }, ?_, rfl, cancelled_core h.toCore client hgr p1 _ hph1
      (by simp only [List.map_append, List.map_cons, List.map_nil]
          exact List.nodup_append.mpr ⟨hnd, List.nodup_singleton _, fun y hy z hz => by
            rw [List.mem_singleton] at hz; subst hz; exact fun e => hnin' (e ▸ hy)⟩)
      (by
        show (if push.val ∈ a.pushIds then a.pushIds else a.pushIds ++ [push.val]) = _
        simp only [hids, List.map_append, List.map_cons, List.map_nil, hnin', ↓reduceIte]) ?_⟩
    · simp only [Http3.commit, Http3.cancel_remembered, hp1, bind_ok]; rfl
    · intro id
      rw [lookupPush_append ps push _ hnin' id]
      simp only [Http3Engine.putPush, hnone, Option.getD_none]
      split_ifs with hid
      · simp [pushRow, h.now]
      · exact hst id

end Http3EngineRefines
