import Http2EngineSendSite

/-! # Local HEADERS: `plan` against `SendHeaders`

The spec's `SendHeaders c id last f` (RFC 9113 sections 5.1, 8.1 and 8.5)
decides, before its `HandleFrame`, whether a frame is sent at all, which
(HEADERS with END_STREAM or not, or an interim head), and what the record
keeps after it. `planS` is that decision and `storeS` the keeping;
`sendHeaders_plan` proves `SendHeaders` is exactly `HandleFrame` of the
planned frame followed by `storeS`, so `planS` is not a copy that could
drift from the spec.

The engine's `plan` takes that decision. `plan_spec` is two-sided: the
engine plans the spec's frame and keeping exactly when the spec sends a
frame, and refuses exactly when the spec sends nothing. A declared
content-length of 2^64 or more is kept as `Beyond`, the spec's
`capLength` of it (owner decision 1).
-/

open Aeneas Aeneas.Std Result
open Http2EngineView Http2EngineLength Http2EngineClassifySpec Http2EngineTable Http2EngineStarts
open Http2Spec Http2Spec.Interface

namespace Http2EngineSendPlan

/-! ## The spec's plan -/

/-- What `SendHeaders` keeps in the record after the frame. -/
inductive HeadS where
  | frame
  | request (declared : Option Nat) (head connect : Bool)
  | response (declared : Option Nat) (empty tunnel : Bool)

/-- `SendHeaders` up to its `HandleFrame`: the frame sent and what the
record keeps, or `none` when the call sends nothing. -/
def planS (c : Connection) (id : Nat) (last : Bool) : Fields → Option (Message × HeadS)
  | .request head connect length =>
    if c.role != .client || (Lookup c id).state != .idle || (head && connect) then none
    else if last && length.any (· != 0) then none
    else some (.headers last, .request (length.map capLength) head connect)
  | .response status length =>
    let s := Lookup c id
    if c.role != .server || s.sendPhase != .initial || status < 100 || 599 < status then none
    else if status < 200 then
      if last then none else some (.interim status, .frame)
    else if s.connectRequested && status < 300 && !s.connectReady then none
    else
      let tunnel := s.connectRequested && status < 300
      let empty := !tunnel && (s.headRequested || status == 204 || status == 304)
      if last && !empty && !tunnel && length.any (· != 0) then none
      else some (.headers last, .response (if empty || tunnel then none else length.map capLength) empty tunnel)
  | .trailers pseudo =>
    if pseudo || (Lookup c id).sendPhase != .body || !last then none
    else some (.headers last, .frame)
  | _ => none

/-- What `SendHeaders` stores after a frame that went out. -/
def storeS (id : Nat) (c : Connection) : HeadS → Connection
  | .frame => c
  | .request declared head connect =>
    let c1 := Put c id { Lookup c id with
      sendDeclared := declared, sendNoContent := false, tunnel := false }
    Put c1 id { Lookup c1 id with headRequested := head, connectRequested := connect }
  | .response declared empty tunnel =>
    Put c id { Lookup c id with sendDeclared := declared, sendNoContent := empty, tunnel := tunnel }

theorem frame_kept (id : Nat) (r : Output × Connection) :
    (if r.1.wire.isEmpty then r else (r.1, storeS id r.2 .frame)) = r := by
  split <;> rfl

/-- `SendHeaders` is `HandleFrame` of the planned frame, then `storeS`
when the frame went out. -/
theorem sendHeaders_plan (c : Connection) (id : Nat) (last : Bool) (f : Fields) :
    SendHeaders c id last f =
      match planS c id last f with
      | none => ({}, c)
      | some (m, hd) =>
        let r := HandleFrame {} c .send id m
        if r.1.wire.isEmpty then r else (r.1, storeS id r.2 hd) := by
  cases f with
  | request head connect length =>
    unfold SendHeaders planS
    by_cases h1 : (c.role != .client || (Lookup c id).state != .idle || (head && connect)) = true
    · simp only [h1, ↓reduceIte]
    · simp only [Bool.not_eq_true] at h1
      simp only [h1, Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.and_true,
        Bool.or_self]
      by_cases h2 : (last && length.any (· != 0)) = true
      · simp [h2]
      · simp only [Bool.not_eq_true] at h2
        simp only [h2, Bool.false_eq_true, ↓reduceIte]
        rcases hH : HandleFrame {} c .send id (.headers last) with ⟨o, c'⟩
        by_cases hw : o.wire.isEmpty = true
        · simp [hw]
        · simp [hw, storeS]
  | response status length =>
    unfold SendHeaders planS
    simp only []
    split
    · rfl
    · split
      · split
        · rfl
        · dsimp only; exact (frame_kept id _).symm
      · split
        · rfl
        · split
          · rename_i hl
            rfl
          · rename_i hl
            rcases hH : HandleFrame {} c .send id (.headers last) with ⟨o, c'⟩
            by_cases hw : o.wire.isEmpty = true
            · simp [hH, hw]
            · simp [hH, hw, storeS]
  | trailers pseudo =>
    unfold SendHeaders planS
    dsimp only
    split
    · rfl
    · exact (frame_kept id _).symm
  | more => rfl
  | done => rfl
  | informational _ => rfl
  | malformed => rfl
  | sized _ => rfl

/-! ## The engine's plan -/

/-- The engine's frame is the spec's message. -/
def SentIs : fictionet_engine_http2.send.Sent → Message → Prop
  | .Headers b, .headers b' => b = b'
  | .Interim st, .interim st' => st.val = st'
  | _, _ => False

/-- What the engine keeps is what the spec keeps. -/
def HeadIs : fictionet_engine_http2.send.Head → HeadS → Prop
  | .Frame, .frame => True
  | .Request d h k, .request d' h' k' => keptLength d = d' ∧ h = h' ∧ k = k'
  | .Response d e t, .response d' e' t' => keptLength d = d' ∧ e = e' ∧ t = t'
  | _, _ => False

/-- Two-sided: the engine refuses exactly when the spec plans no frame,
and plans the spec's frame and keeping otherwise. -/
def PlanIs : Option (fictionet_engine_http2.send.Sent × fictionet_engine_http2.send.Head) →
    Option (Message × HeadS) → Prop
  | none, p => p = none
  | some (st, hd), some (m, h) => SentIs st m ∧ HeadIs hd h
  | some _, none => False

theorem keptLength_absent : keptLength .Absent = none := rfl

/-- The engine's `Declared` read from the fields, kept: the spec's
`capLength` of the declared number. -/
theorem keptLength_declared (d : fictionet_engine_http2.fields.Declared) (n : Option Nat)
    (hd : DeclaredIs d n) : keptLength d = n.map capLength := by
  cases d <;> cases n <;> simp only [DeclaredIs] at hd
  · rfl
  · rename_i v m
    subst hd
    have : v.val < 2 ^ 64 := by scalar_tac
    simp [keptLength, capLength]; omega
  · rename_i m
    simp [keptLength, capLength]; omega

/-- RFC 9113 section 8.1.1 (`send` in `SendHeaders`): the content-length a
record keeps. A message that ends here with a declared non-zero length
sends nothing; otherwise the record keeps `capLength` of the declared
length (owner decision 1). -/
theorem stored_length_spec (d : fictionet_engine_http2.fields.Declared) (n : Option Nat)
    (hd : DeclaredIs d n) (last plain : Bool) :
    ∃ r, fictionet_engine_http2.send.stored_length d last plain = ok r ∧
      (plain = false → r = some .Absent) ∧
      (plain = true → match r with
        | none => (last && n.any (· != 0)) = true
        | some dv => (last && n.any (· != 0)) = false ∧ keptLength dv = n.map capLength) := by
  have hk := keptLength_declared d n hd
  unfold fictionet_engine_http2.send.stored_length
  cases plain
  · exact ⟨_, rfl, fun _ => rfl, fun h => absurd h (by simp)⟩
  · cases d with
    | Absent =>
      cases n with
      | none => exact ⟨_, rfl, fun h => absurd h (by simp), fun _ => by simp [keptLength]⟩
      | some _ => exact absurd hd (by simp [DeclaredIs])
    | Beyond =>
      cases n with
      | none => exact absurd hd (by simp [DeclaredIs])
      | some m =>
        simp only [DeclaredIs] at hd
        have hm : m ≠ 0 := by omega
        cases last
        · exact ⟨_, rfl, fun h => absurd h (by simp), fun _ => ⟨by simp, hk⟩⟩
        · exact ⟨none, rfl, fun h => absurd h (by simp), fun _ => by simp [hm]⟩
    | Exactly v =>
      cases n with
      | none => exact absurd hd (by simp [DeclaredIs])
      | some m =>
        simp only [DeclaredIs] at hd
        subst hd
        by_cases e : v.val = 0
        · have hv0 : v = 0#u64 := UScalar.eq_of_val_eq (by simp [e])
          refine ⟨some (.Exactly v), by simp [hv0], fun h => absurd h (by simp),
            fun _ => ⟨by simp [e], hk⟩⟩
        · have hv0 : v ≠ 0#u64 := fun q => e (by rw [q]; rfl)
          cases last
          · exact ⟨some (.Exactly v), by simp, fun h => absurd h (by simp), fun _ => ⟨by simp, hk⟩⟩
          · exact ⟨none, by simp [hv0], fun h => absurd h (by simp), fun _ => by simp [e]⟩

theorem stored_length_kept (d : fictionet_engine_http2.fields.Declared) (last : Bool) :
    fictionet_engine_http2.send.stored_length d last false = ok (some .Absent) := rfl

set_option maxHeartbeats 1000000 in
/-- RFC 9113 sections 5.1, 8.1, 8.1.1 and 8.5: on a record read as the
spec's `Lookup` and a classification that is the spec's, the engine's
`plan` refuses exactly when the spec's `planS` sends nothing, and
otherwise plans the spec's frame and keeps what the spec keeps. -/
theorem plan_spec {B : Type} (x : Conn B) (c : Connection) (hrole : c.role = role x.role)
    (id : Nat) (s : RecordOf) (hs : stream s = Lookup c id) (last : Bool)
    (cl : fictionet_engine_http2.fields.Classified) (f : Fields) (hcl : ClassifiedIs cl f) :
    ∃ r, fictionet_engine_http2.send.Http2.plan x s last cl = ok r ∧
      PlanIs r (planS c id last f) := by
  cases cl with
  | Malformed =>
    cases f <;> simp only [ClassifiedIs] at hcl
    exact ⟨none, rfl, rfl⟩
  | Trailers =>
    cases f <;> simp only [ClassifiedIs] at hcl
    rename_i p
    cases p
    rotate_left
    · exact hcl.elim
    unfold fictionet_engine_http2.send.Http2.plan planS
    rw [← hs]
    cases hp : s.send_phase <;> cases last <;>
      simp [stream, phase, hp, PlanIs, SentIs, HeadIs]
  | Request head connect length =>
    cases f <;> simp only [ClassifiedIs] at hcl
    rename_i head' connect' n
    obtain ⟨rfl, rfl, hd⟩ := hcl
    obtain ⟨r, hr, -, hq⟩ := stored_length_spec length n hd last true
    have hq := hq rfl
    have hst : (Lookup c id).state = state s.state := by rw [← hs]; rfl
    unfold fictionet_engine_http2.send.Http2.plan planS
    simp only [role_server_spec, idle_spec, bind_ok, hr, hst, hrole]
    cases r with
    | none =>
      refine ⟨none, ?_, ?_⟩
      · cases hro : x.role <;> cases hs' : s.state <;> cases head <;> cases connect <;>
          simp [Http2EngineView.role, idleS]
      · split <;> simp_all [PlanIs]
    | some dv =>
      obtain ⟨hlast, hdv⟩ := hq
      cases hro : x.role <;> cases hs' : s.state <;> cases head <;> cases connect <;>
        simp [Http2EngineView.role, idleS, state, hlast, PlanIs, SentIs, HeadIs, hdv]
  | Response status length =>
    cases f <;> simp only [ClassifiedIs] at hcl
    rename_i st n
    obtain ⟨rfl, hd⟩ := hcl
    obtain ⟨r, hr, -, hq⟩ := stored_length_spec length n hd last true
    have hq := hq rfl
    have hl : (Lookup c id) = stream s := hs.symm
    unfold fictionet_engine_http2.send.Http2.plan fictionet_engine_http2.send.Http2.plan_response
      planS
    simp only [hl, hrole, role_server_spec, bind_ok]
    have h100 := UScalar.lt_equiv status 100#u32
    have h200 := UScalar.lt_equiv status 200#u32
    have h300 := UScalar.lt_equiv status 300#u32
    have h599 := UScalar.lt_equiv 599#u32 status
    have h204 := UScalar.eq_equiv status 204#u32
    have h304 := UScalar.eq_equiv status 304#u32
    have v100 : (100#u32 : U32).val = 100 := rfl
    have v200 : (200#u32 : U32).val = 200 := rfl
    have v300 : (300#u32 : U32).val = 300 := rfl
    have v599 : (599#u32 : U32).val = 599 := rfl
    have v204 : (204#u32 : U32).val = 204 := rfl
    have v304 : (304#u32 : U32).val = 304 := rfl
    simp only [h100, h200, h300, h599, h204, h304, v100, v200, v300, v599, v204, v304]
    cases hro : x.role
    · refine ⟨none, by cases s.send_phase <;> simp [Http2EngineView.role, fictionet_engine_http2.streams.Phase.initial],
        ?_⟩
      simp [PlanIs, Http2EngineView.role]
    cases hp : s.send_phase
    rotate_left
    · refine ⟨none, by simp [Http2EngineView.role, fictionet_engine_http2.streams.Phase.initial],
        ?_⟩
      simp [PlanIs, Http2EngineView.role, stream, phase, hp]
    · refine ⟨none, by simp [Http2EngineView.role, fictionet_engine_http2.streams.Phase.initial],
        ?_⟩
      simp [PlanIs, Http2EngineView.role, stream, phase, hp]
    by_cases g1 : status.val < 100 ∨ 599 < status.val
    · refine ⟨none, by simp [Http2EngineView.role, fictionet_engine_http2.streams.Phase.initial, g1],
        ?_⟩
      simp [PlanIs, Http2EngineView.role, stream, phase, hp, g1]
    have hlo : ¬ status.val < 100 := fun h => g1 (Or.inl h)
    have hhi : ¬ 599 < status.val := fun h => g1 (Or.inr h)
    by_cases g2 : status.val < 200
    · cases last
      · refine ⟨some (.Interim status, .Frame), by
          simp [Http2EngineView.role, fictionet_engine_http2.streams.Phase.initial, hlo, hhi, g2], ?_⟩
        simp [PlanIs, SentIs, HeadIs, Http2EngineView.role, stream, phase, hp, hlo, hhi, g2]
      · refine ⟨none, by
          simp [Http2EngineView.role, fictionet_engine_http2.streams.Phase.initial, hlo, hhi, g2],
          ?_⟩
        simp [PlanIs, Http2EngineView.role, stream, phase, hp, hlo, hhi, g2]
    have g2' : 200 ≤ status.val := by omega
    cases r with
    | none =>
      have hlast : last = true := by cases last <;> simp_all
      subst hlast
      have hq' : n.any (fun x => x != 0) = true := by simpa using hq
      by_cases g3 : status.val < 300 <;> by_cases g4 : status.val = 204 <;>
        by_cases g5 : status.val = 304 <;> (try (exfalso; omega)) <;>
        cases hcr : s.connect_requested <;> cases hrd : s.connect_ready <;>
        cases hhr : s.head_requested <;>
        simp [Http2EngineView.role, fictionet_engine_http2.streams.Phase.initial, stream, phase,
          hp, hcr, hrd, hhr, hlo, hhi, g2, g3, g4, g5, hr, stored_length_kept, PlanIs, SentIs, HeadIs, hq', keptLength_absent]
    | some dv =>
      obtain ⟨hlast, hdv⟩ := hq
      by_cases g3 : status.val < 300 <;> by_cases g4 : status.val = 204 <;>
        by_cases g5 : status.val = 304 <;> (try (exfalso; omega)) <;>
        cases hcr : s.connect_requested <;> cases hrd : s.connect_ready <;>
        cases hhr : s.head_requested <;> cases last <;>
        (try simp only [Bool.true_and] at hlast) <;>
        simp [Http2EngineView.role, fictionet_engine_http2.streams.Phase.initial, stream, phase,
          hp, hcr, hrd, hhr, hlo, hhi, g2, g3, g4, g5, hr, stored_length_kept, PlanIs, SentIs,
          HeadIs, hdv, hlast, keptLength_absent]

#print axioms sendHeaders_plan
#print axioms stored_length_spec
#print axioms plan_spec

end Http2EngineSendPlan
