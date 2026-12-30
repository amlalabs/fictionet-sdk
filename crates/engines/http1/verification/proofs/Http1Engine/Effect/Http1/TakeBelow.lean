module
public import Http1Engine.Effect.Http1.Active
import all FictionetEngineHttp1.Groups.rules_Http1_timed_out
import all FictionetEngineHttp1.Groups.rules_Http1_idle_deadline
import all FictionetEngineHttp1.Groups.rules_RULE_EVENTS
public import Http1Engine.Effect.Core.Octets
import all FictionetEngineHttp1.Groups.rules_Http1_receive_stream
@[expose] public section

/-! # Effect lemma for `rules.Http1.receive_stream` -/

open Aeneas Aeneas.Std Result fictionet_engine_http1
open Http1EngineLengthBody (ok_eq_ok olen octets_len)

namespace Http1EngineRuns

set_option autoImplicit false

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)

/-- Empty input leaves the clock alone. Nonempty input counts at the
current instant unless a timeout already has priority. -/
def Arrival (s : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (len : Usize) (stamp : U64) : Prop :=
  if len != 0#usize then
    ∃ late, rules.Http1.timed_out aR aM cB hH kK cC s = ok late ∧
      stamp = if late then s.last_activity else s.now
  else stamp = s.last_activity

/-- Exact run relation of `rules.Http1.receive_stream`. -/
inductive TakeBelowRun (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (ev : fictionet_interface_byte_stream.Event B) : Prop where
  | dataOverrun (span : fictionet_core.byte_stream.octets.Octets B)
      (hev : ev = .Data span) (len blen : Usize)
      (hlen : fictionet_core.byte_stream.octets.Octets.len aR span = ok len)
      (hblen : fictionet_core.byte_stream.octets.Octets.backing_len aR span = ok blen)
      (hbad : ((core.option.Option.is_some s.segment || decide (len > s.config.stream_segment)) ||
        decide (blen > s.config.stream_backing)) = true)
      (hs' : s' = { s with below := .Failed, overrun := true })
  | dataLoaded (span : fictionet_core.byte_stream.octets.Octets B)
      (hev : ev = .Data span) (len blen : Usize)
      (hlen : fictionet_core.byte_stream.octets.Octets.len aR span = ok len)
      (hblen : fictionet_core.byte_stream.octets.Octets.backing_len aR span = ok blen)
      (hok : ((core.option.Option.is_some s.segment || decide (len > s.config.stream_segment)) ||
        decide (blen > s.config.stream_backing)) = false)
      (held : Held B) (hbytes : held.bytes = span) (hat : held.«at» = 0#usize)
      (stamp : U64) (activity : Arrival aR aM cB hH kK cC s len stamp)
      (hs' : s' = { s with segment := some held, last_activity := stamp })
  | endedOpen (ending : fictionet_interface_byte_stream.ReceiveEnd) (hev : ev = .Ended ending)
      (hopen : s.below = .Open) (hs' : s' = { s with below := .Ended ending })
  | endedOther (ending : fictionet_interface_byte_stream.ReceiveEnd) (hev : ev = .Ended ending)
      (hnopen : s.below ≠ .Open) (hs' : s' = s)
  | readFailed (err : fictionet_interface_byte_stream.Failure) (hev : ev = .ReadFailed err)
      (hs' : s' = { s with below := .Failed })
  | writeFailed (err : fictionet_interface_byte_stream.Failure) (hev : ev = .WriteFailed err)
      (hs' : s' = { s with below := .Failed })
  | failed (err : fictionet_interface_byte_stream.Failure) (hev : ev = .Failed err)
      (hs' : s' = { s with below := .Failed })
  | writeFinished (hev : ev = .WriteFinished) (hs' : s' = s)
  | closed (hev : ev = .Closed) (hs' : s' = s)

/-- Two-way effect lemma for `rules.Http1.receive_stream`. -/
theorem http1_take_below_iff (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (ev : fictionet_interface_byte_stream.Event B) :
    rules.Http1.receive_stream aR aM cB hH kK cC s ev = ok s' ↔
      TakeBelowRun aR aM cB hH kK cC s s' ev := by
  unfold rules.Http1.receive_stream
  constructor
  · intro h
    cases ev with
    | Data span =>
      ok_simp h
      refine h.elim fun len sizes => ?_
      obtain ⟨hlen, blen, hblen, h⟩ := sizes
      split at h
      · rename_i hbad
        exact .dataOverrun span rfl len blen hlen hblen hbad (ok_eq_ok.mp h).symm
      · rename_i hok
        split at h
        · rename_i positive
          obtain ⟨late, check, h⟩ := Http1EngineLengthBody.bind_eq_ok.mp h
          cases late <;> simp [active_eq] at h
          · exact .dataLoaded span rfl len blen hlen hblen (by simpa using hok)
              _ rfl rfl s.now (by rw [Arrival, ite_eq_left positive]; exact ⟨_, check, rfl⟩) h.symm
          · exact .dataLoaded span rfl len blen hlen hblen (by simpa using hok)
              _ rfl rfl s.last_activity (by rw [Arrival, ite_eq_left positive]; exact ⟨_, check, rfl⟩) h.symm
        · rename_i empty
          exact .dataLoaded span rfl len blen hlen hblen (by simpa using hok)
            _ rfl rfl s.last_activity (by rw [Arrival, ite_eq_right empty]) (ok_eq_ok.mp h).symm
    | Ended ending =>
      cases hb : s.below with
      | Open =>
        rw [hb] at h; simp at h
        exact .endedOpen ending rfl hb h.symm
      | Ended _ | Failed =>
        rw [hb] at h; simp at h
        have hseq : ({ s with below := s.below } : Http1 B H K C HEAD LINES PENDING USER WIRE) = s := rfl
        rw [← hb, hseq] at h
        exact .endedOther ending rfl (by rw [hb]; simp) h.symm
    | ReadFailed err => exact .readFailed err rfl (ok_eq_ok.mp h).symm
    | WriteFailed err => exact .writeFailed err rfl (ok_eq_ok.mp h).symm
    | Failed err => exact .failed err rfl (ok_eq_ok.mp h).symm
    | WriteFinished => exact .writeFinished rfl (ok_eq_ok.mp h).symm
    | Closed => exact .closed rfl (ok_eq_ok.mp h).symm
  · intro h
    cases h with
    | dataOverrun span hev len blen hlen hblen hbad hs' =>
      rw [hev]; simp only [hlen, bind_ok, hblen, hbad, ↓reduceIte, hs']
    | dataLoaded span hev len blen hlen hblen hok held hbytes hat stamp activity hs' =>
      cases held; simp only at hbytes hat; subst hbytes hat
      rw [hev]; simp only [hlen, bind_ok, hblen, hok, Bool.false_eq_true, ↓reduceIte, hs']
      unfold Arrival at activity
      split at activity
      · rename_i positive
        obtain ⟨late, checked, rfl⟩ := activity
        cases late <;> simp [positive, checked, active_eq]
      · rename_i empty
        rw [ite_eq_right empty, activity]
    | endedOpen ending hev hopen hs' => simp [hev, hopen, hs']
    | endedOther ending hev hnopen hs' =>
      cases hb : s.below with
      | Open => exact absurd hb hnopen
      | Ended _ | Failed => simp [hev, hs']; rw [← hb]
    | readFailed err hev hs' => simp [hev, hs']
    | writeFailed err hev hs' => simp [hev, hs']
    | failed err hev hs' => simp [hev, hs']
    | writeFinished hev hs' => simp [hev, hs']
    | closed hev hs' => simp [hev, hs']

/-- A transport span within the configured limits is loaded at offset zero. -/
theorem take_below_data (s : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (span : fictionet_core.byte_stream.octets.Octets B) (len backing : Usize)
    (hlen : fictionet_core.byte_stream.octets.Octets.len aR span = ok len)
    (hbacking : fictionet_core.byte_stream.octets.Octets.backing_len aR span = ok backing)
    (initial : s.now = s.last_activity) (off : s.config.idle_timeout = none)
    (fits : ((core.option.Option.is_some s.segment || decide (len > s.config.stream_segment)) ||
      decide (backing > s.config.stream_backing)) = false) :
    ∃ held, rules.Http1.receive_stream aR aM cB hH kK cC s (.Data span) =
      ok { s with segment := some held } ∧ held.bytes = span ∧ held.«at» = 0#usize := by
  unfold rules.Http1.receive_stream
  simp only [hlen, bind_ok, hbacking, fits, Bool.false_eq_true, ↓reduceIte]
  split <;> simp only [rules.Http1.timed_out, rules.Http1.idle_deadline, off, active_eq, initial,
    bind_ok, Bool.false_eq_true, ↓reduceIte] <;> exact ⟨_, rfl, rfl, rfl⟩

/-- Postcondition of `rules.Http1.receive_stream`. -/
inductive TakeBelowOutcome (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE) : Prop where
  | sameCore (h : SameCore { s with below := s'.below } s') (hu : s'.user = s.user)
  | loaded (held : Held B) (stamp : U64)
      (hle : olen held.bytes ≤ s.config.stream_segment.val)
      (eq : s' = { s with segment := some held, last_activity := stamp })

theorem http1_take_below_effect (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (ev : fictionet_interface_byte_stream.Event B)
    (h : rules.Http1.receive_stream aR aM cB hH kK cC s ev = ok s') :
    TakeBelowOutcome s s' := by
  cases (http1_take_below_iff aR aM cB hH kK cC s s' ev).mp h with
  | dataLoaded span _ len _ hlen _ hok held hbytes _ stamp _ hs' =>
    have hle : olen held.bytes ≤ s.config.stream_segment.val := by
      rw [hbytes]
      have h1 : len.val ≤ s.config.stream_segment.val := by
        simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, gt_iff_lt, UScalar.lt_equiv] at hok; omega
      have := octets_len aR span len hlen
      omega
    exact .loaded held stamp hle hs'
  | dataOverrun _ _ _ _ _ _ _ hs' | endedOpen _ _ _ hs' | endedOther _ _ _ hs'
  | readFailed _ _ hs' | writeFailed _ _ hs' | failed _ _ hs' | writeFinished _ hs' | closed _ hs' =>
    subst hs'; exact .sameCore SameCore.of_rfl rfl

end Http1EngineRuns
