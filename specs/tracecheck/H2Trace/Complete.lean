import H2Trace.Run

/-!
# The checker is complete: a rejection refutes the relation

`check` fixes the receiver judgement to `env₀`. The relation lets every
step choose any `Env`. For the responses the relation uses (accept and
discard) the choice does not matter: an `Env` only adds violations that
are not mandatory (`resourceViolations`, `timeoutViolations`) or turns
stream errors on a stream this endpoint reset from dropped into optional
(`afterStreamReported`), so the mandatory violations, and with them the
verdict and the next state, are the same under every `Env`.

The one place `check` picks a witness is a sent field block that is not
finished (`SendCompressionValid` asks for some valid continuation; `check`
tries the continuation the capture shows). For captures whose sent field
blocks each end in one frame (`blocksEnd`), `check` is exactly the
relation: `check_complete`, and so `check_iff`.
-/

namespace H2Trace
open Http2

/-- The mandatory violations of a list. -/
def mandatory (vs : List Violation) : List Violation := vs.filter (·.mandatory)

theorem all_not_mandatory_iff (vs : List Violation) :
    vs.all (fun v => !v.mandatory) = true ↔ mandatory vs = [] := by
  simp [mandatory, List.filter_eq_nil_iff]

theorem mandatory_append (a b : List Violation) :
    mandatory (a ++ b) = mandatory a ++ mandatory b := by
  simp [mandatory, List.filter_append]

theorem mandatory_resource (env : Env) (t : FrameType) (s : Nat) :
    mandatory (resourceViolations env t s) = [] := by
  unfold resourceViolations
  split
  · split <;> simp [mandatory, Violation.mayConn, Violation.mayStrm]
  · rfl

theorem mandatory_timeout (env : Env) (c : Conn) :
    mandatory (timeoutViolations env c) = [] := by
  unfold timeoutViolations
  split <;> simp [mandatory, Violation.mayConn]

/-- Whether this endpoint has sent RST_STREAM on stream `s`. -/
def resetSent (c : Conn) (s : Nat) : Bool :=
  match c.streamState s with
  | .closed _ true _ => true
  | _ => false

theorem mandatory_dropStream (s : Nat) (b : Bool) (vs : List Violation) :
    mandatory (vs.filterMap fun v =>
      if v.scope == .stream s then
        if b then some { v with mandatory := false } else none
      else some v) = (mandatory vs).filter (fun v => !(v.scope == .stream s)) := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    simp only [List.filterMap_cons, mandatory, List.filter_cons] at ih ⊢
    by_cases hs : (v.scope == .stream s) = true <;> cases b <;>
      by_cases hm : v.mandatory = true <;> simp_all

theorem mandatory_afterStreamReported (env : Env) (c : Conn) (s : Nat) (vs : List Violation) :
    mandatory (afterStreamReported env c s vs) =
      if resetSent c s then (mandatory vs).filter (fun v => !(v.scope == .stream s))
      else mandatory vs := by
  unfold afterStreamReported resetSent
  cases hst : c.streamState s with
  | closed by_ r saw =>
    cases r
    · simp
    · simp only [↓reduceIte]
      exact mandatory_dropStream s (env.rttSinceReset s) vs
  | _ => simp

theorem mandatory_afterPeerReset (c : Conn) (s : Nat) (vs : List Violation) :
    mandatory (afterPeerReset c s vs) =
      if s != 0 && c.streams.resetReceived s then
        (mandatory vs).filter (fun v => !(v.scope == .stream s))
      else mandatory vs := by
  unfold afterPeerReset
  split
  · induction vs with
    | nil => rfl
    | cons v vs ih =>
      simp only [List.map_cons, mandatory, List.filter_cons] at ih ⊢
      rw [ih]
      by_cases hs : (v.scope == .stream s) = true <;> by_cases hm : v.mandatory = true <;>
        simp_all
  · rfl

/-- The mandatory violations of a received frame do not depend on `Env`. -/
theorem mandatory_receiveViolationsAt (dec : HpackDecoder) (env : Env) (c : Conn)
    (h : FrameHeader) (p : Bytes) (view : Settings) :
    mandatory (receiveViolationsAt dec env c h p view) =
      mandatory (receiveViolationsAt dec env₀ c h p view) := by
  unfold receiveViolationsAt
  simp only [mandatory_afterPeerReset, mandatory_afterStreamReported, mandatory_append,
    List.append_nil,
    mandatory_resource, mandatory_timeout]

theorem allowed_env (dec : HpackDecoder) (env : Env) (c : Conn) (h : FrameHeader) (p : Bytes)
    (view : Settings) :
    (receiveViolationsAt dec env c h p view).all (fun v => !v.mandatory) =
      (receiveViolationsAt dec env₀ c h p view).all (fun v => !v.mandatory) := by
  rw [Bool.eq_iff_iff, all_not_mandatory_iff, all_not_mandatory_iff,
    mandatory_receiveViolationsAt]

theorem observeSettings_env (dec : HpackDecoder) (env : Env) (c : Conn) (h : FrameHeader)
    (p : Bytes) (r : Response) :
    c.observeSettings dec env h p r = c.observeSettings dec env₀ h p r := by
  unfold Conn.observeSettings
  cases r <;> simp only [allowed_env]

/-- Every sent frame that carries a field block fragment ends its block. -/
def blocksEnd : List Obs → Bool
  | [] => true
  | .sent bs :: rest =>
    (match frameOf bs with
     | some f => f.fragment.isNone || f.endsBlock
     | none => true) && blocksEnd rest
  | .received _ :: rest => blocksEnd rest

theorem allowedAt_complete {c : Conn} {h : FrameHeader} {p : Bytes} {view : Settings}
    {env : Env} {f : Frame}
    (hr : ReceiveAllowedAt rfcHpackDecoder env c h p view (acceptance c h f)) :
    allowedAt c h p view (acceptance c h f) = true := by
  unfold acceptance at hr ⊢
  by_cases hd : c.discardable h.streamId = true
  · simp only [hd, ↓reduceIte] at hr ⊢
    obtain ⟨_, hv⟩ := hr
    simp only [allowedAt, fastHpackDecoder_eq, hd, Bool.true_and, List.all_eq_true]
    intro v hv'
    have := hv v hv'
    cases hm : v.mandatory <;> simp_all
  · simp only [hd, Bool.false_eq_true, ↓reduceIte] at hr ⊢
    obtain ⟨hd', hv, hf⟩ := hr
    have h1 : (receiveViolationsAt rfcHpackDecoder env c h p view).all
        (fun v => !v.mandatory) = true :=
      List.all_eq_true.mpr (fun v hv' => by simp [hv v hv'])
    rw [allowed_env] at h1
    simp [allowedAt, fastHpackDecoder_eq, hd', hf, h1]

/-- Completeness: for captures whose sent field blocks each end in one
frame, a run of the spec's endpoint is accepted by the checker. -/
theorem check_complete : ∀ (c : Conn) (obs : List Obs), blocksEnd obs = true →
    Conforms c obs → check c obs = true
  | _, [], _, _ => rfl
  | c, .sent bs :: rest, hb, ⟨e, c', env, he, hs, hr⟩ => by
    simp only [blocksEnd, Bool.and_eq_true] at hb
    obtain ⟨hb1, hb2⟩ := hb
    cases hf : frameOf bs with
    | none => simp [eventOf, hf] at he
    | some f =>
      by_cases henc : encode f = bs
      · simp only [eventOf, hf, henc, ↓reduceIte, Option.some.injEq] at he
        subst he
        cases hs with
        | send hv =>
          obtain ⟨hviol, hcomp⟩ := hv
          simp only [check, hf, Bool.and_eq_true, decide_eq_true_eq]
          refine ⟨⟨⟨henc, hviol⟩, ?_⟩, check_complete _ rest hb2 hr⟩
          unfold compressionOk
          unfold SendCompressionValid at hcomp
          cases hfr : f.fragment with
          | none => rfl
          | some fragment =>
            have hb1 : f.endsBlock = true := by simpa [hf, hfr] using hb1
            simp only [hb1, hfr, ↓reduceIte, fastHpackDecoder_eq] at hcomp ⊢
            exact hcomp
      · simp [eventOf, hf, henc] at he
  | c, .received bs :: rest, hb, ⟨e, c', env, he, hs, hr⟩ => by
    simp only [blocksEnd] at hb
    cases hph : parseHeader bs with
    | none => simp [eventOf, hph] at he
    | some hp =>
      obtain ⟨hd, p⟩ := hp
      cases hf : frameOf bs with
      | none => simp [eventOf, hph, hf] at he
      | some f =>
        simp only [eventOf, hph, hf, Option.some.injEq] at he
        subst he
        cases hs with
        | recv hcl hmg hparse hlen hra hrf =>
          rw [hph] at hparse
          simp only [Option.some.injEq, Prod.mk.injEq] at hparse
          obtain ⟨rfl, rfl⟩ := hparse
          simp only [check, hph, hf, Bool.and_eq_true]
          refine ⟨?_, ?_⟩
          · obtain ⟨_, hra⟩ := hra
            have hex : ∃ view ∈ c.localViews,
                ReceiveAllowedAt rfcHpackDecoder env c hd p view (acceptance c hd f) := by
              unfold acceptance at hra ⊢
              by_cases hx : c.discardable hd.streamId = true
              · simp only [hx, ↓reduceIte] at hra ⊢; exact hra
              · simp only [hx, Bool.false_eq_true, ↓reduceIte] at hra ⊢; exact hra
            obtain ⟨view, hview, hat⟩ := hex
            simp only [recvOk, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
              List.any_eq_true]
            exact ⟨⟨⟨⟨hcl, hmg⟩, hph⟩, hlen⟩, view, hview, allowedAt_complete hat⟩
          · rw [observeSettings_env, ← fastHpackDecoder_eq] at hr
            exact check_complete _ rest hb hr

theorem check_iff (c : Conn) (obs : List Obs) (hb : blocksEnd obs = true) :
    check c obs = true ↔ Conforms c obs :=
  ⟨check_sound c obs, check_complete c obs hb⟩

/-- A rejection by the checker refutes the relation, for captures whose sent
field blocks each end in one frame. -/
theorem rejects {c : Conn} {obs : List Obs} (hb : blocksEnd obs = true)
    (h : check c obs = false) : ¬ Conforms c obs := fun hc => by
  rw [check_complete c obs hb hc] at h; cases h

end H2Trace
