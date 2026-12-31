module
public import OctetsProofs
public import Http1Engine.Effect.Http1.ReleaseSegment
public import Http1Engine.Effect.Http1.Extra
import all FictionetEngineHttp1.Groups.rules_Http1_read_message
@[expose] public section

/-! # Effect lemma for `rules.Http1.read_message` -/

open Aeneas Aeneas.Std Result fictionet_engine_http1
open Http1EngineLengthBody (ok_eq_ok bind_eq_ok)

namespace Http1EngineRuns

set_option autoImplicit false

section ReadMessageEffect

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)

/-- A positive unread count and a decoder that returned neither data nor
an event cannot make progress by repeating the same call. -/
def readStalled (held : Held B) (consumed : Usize) : Bool :=
  decide (held.at < OctetsProofs.length held.bytes) && decide (consumed = 0#usize)

private def noEvent (s : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (cursor len consumed : Usize) : Result (Bool × Http1 B H K C HEAD LINES PENDING USER WIRE) :=
  if decide (cursor < len) && decide (consumed = 0#usize) then
    ok (true, { s with below := .Failed, overrun := true })
  else ok (true, s)

/-- Outcome of the post-`Decoder.step` dispatch inside `read_message`. -/
inductive StepDispatchOutcome (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (held : Held B) (i : Usize) (d' : fictionet_proto_http1.http1.decoder.Decoder HEAD LINES)
    (step : fictionet_proto_http1.http1.decoder.Step) (b3 : Bool) : Prop where
  | noneStay (hev : step.event = none) (hnc : step.stop ≠ some .Close)
      (eq : s' = { s with decoder := d', segment := some { held with «at» := i },
                          below := if readStalled held step.consumed then .Failed else s.below,
                          overrun := if readStalled held step.consumed then true else s.overrun,
                          reading := { s.reading with
                            started := b3,
                            again := (core.option.Option.is_some step.event && core.option.Option.is_none step.stop) } })
  | noneGaveUp (hev : step.event = none) (hcl : step.stop = some .Close)
      (hgu : rules.Http1.gave_up aR aM cB hH kK cC
        { s with decoder := d', segment := some { held with «at» := i },
                 reading := { s.reading with
                   started := b3,
                   again := (core.option.Option.is_some step.event && core.option.Option.is_none step.stop) } } = ok s')
  | someEvent (ev : fictionet_proto_http1.http1.decoder.Event) (hev : step.event = some ev)
      (hdec : rules.Http1.decoded aR aM cB hH kK cC
        { s with decoder := d', segment := some { held with «at» := i },
                 reading := { s.reading with
                   started := b3,
                   again := (core.option.Option.is_some step.event && core.option.Option.is_none step.stop) } }
        ev held.at = ok s')

/-- Data of one `Decoder.step` run inside `read_message`. -/
structure ReadMsgStepPost (s s_step s' : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (held : Held B) (s0 s1 : Slice U8)
    (step : fictionet_proto_http1.http1.decoder.Step)
    (d' : fictionet_proto_http1.http1.decoder.Decoder HEAD LINES)
    (i : Usize) (b3 : Bool) : Prop where
  seg_eq : s.segment = some held
  bytes0 : fictionet_core.byte_stream.octets.Octets.bytes aR held.bytes = ok s0
  tail : fields.tail s0 held.at = ok s1
  dec_step : fictionet_proto_http1.http1.decoder.Decoder.step s_step.decoder s1 = ok (step, d')
  consumed_add : held.at + step.consumed = ok i
  b3_eq : b3 = core.option.Option.is_none step.stop
  disp : StepDispatchOutcome aR aM cB hH kK cC s_step s' held i d' step b3

/-- Exact branch relation for `rules.Http1.read_message`. -/
inductive ReadMessageRun (s : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (res : Bool × Http1 B H K C HEAD LINES PENDING USER WIRE) : Prop where
  | eos
      (hseg : s.segment = none)
      (heos : rules.Http1.end_of_stream aR aM cB hH kK cC s = ok res)
  | release
      (held : Held B) (len : Usize)
      (hseg : s.segment = some held)
      (hlen : fictionet_core.byte_stream.octets.Octets.len aR held.bytes = ok len)
      (hge : held.at ≥ len) (hnag : s.reading.again = false)
      (hrel : rules.Http1.release_segment aR aM cB hH kK cC s false = ok res)
  | extra
      (held : Held B) (len : Usize) (s1 : Http1 B H K C HEAD LINES PENDING USER WIRE)
      (hseg : s.segment = some held)
      (hlen : fictionet_core.byte_stream.octets.Octets.len aR held.bytes = ok len)
      (hguard : ¬ (held.at ≥ len) ∨ s.reading.again = true)
      (hsf : s.reading.started = false) (hcl : s.server = false)
      (hold : connection.Rules.oldest s.rules = ok none)
      (hextra : rules.Http1.extra aR aM cB hH kK cC s = ok s1)
      (hres : res = (true, s1))
  | stepped
      (held : Held B) (len : Usize)
      (hseg : s.segment = some held)
      (hlen : fictionet_core.byte_stream.octets.Octets.len aR held.bytes = ok len)
      (hguard : ¬ (held.at ≥ len) ∨ s.reading.again = true)
      (hst : s.reading.started = true)
      (s' : Http1 B H K C HEAD LINES PENDING USER WIRE)
      (s0 s1 : Slice U8) (step : fictionet_proto_http1.http1.decoder.Step)
      (d' : fictionet_proto_http1.http1.decoder.Decoder HEAD LINES) (i : Usize) (b3 : Bool)
      (hpost : ReadMsgStepPost aR aM cB hH kK cC s s s' held s0 s1 step d' i b3)
      (hres : res = (true, s'))
  | startedServer
      (held : Held B) (len : Usize)
      (hseg : s.segment = some held)
      (hlen : fictionet_core.byte_stream.octets.Octets.len aR held.bytes = ok len)
      (hguard : ¬ (held.at ≥ len) ∨ s.reading.again = true)
      (hsf : s.reading.started = false) (hsrv : s.server = true)
      (d0 : fictionet_proto_http1.http1.decoder.Decoder HEAD LINES)
      (hd0 : fictionet_proto_http1.http1.decoder.Decoder.impl.request s.decoder = ok d0)
      (s' : Http1 B H K C HEAD LINES PENDING USER WIRE)
      (s0 s1 : Slice U8) (step : fictionet_proto_http1.http1.decoder.Step)
      (d' : fictionet_proto_http1.http1.decoder.Decoder HEAD LINES) (i : Usize) (b3 : Bool)
      (hpost : ReadMsgStepPost aR aM cB hH kK cC s
        { s with decoder := d0, reading := { s.reading with started := true } }
        s' held s0 s1 step d' i b3)
      (hres : res = (true, s'))
  | startedClient
      (held : Held B) (len : Usize)
      (hseg : s.segment = some held)
      (hlen : fictionet_core.byte_stream.octets.Octets.len aR held.bytes = ok len)
      (hguard : ¬ (held.at ≥ len) ∨ s.reading.again = true)
      (hsf : s.reading.started = false) (hcl : s.server = false)
      (exchange : connection.Info) (ho : connection.Rules.oldest s.rules = ok (some exchange))
      (d_resp : fictionet_proto_http1.http1.decoder.Decoder HEAD LINES)
      (hd_resp : fictionet_proto_http1.http1.decoder.Decoder.impl.response s.decoder exchange.asked = ok d_resp)
      (s' : Http1 B H K C HEAD LINES PENDING USER WIRE)
      (s0 s1 : Slice U8) (step : fictionet_proto_http1.http1.decoder.Step)
      (d' : fictionet_proto_http1.http1.decoder.Decoder HEAD LINES) (i : Usize) (b3 : Bool)
      (hpost : ReadMsgStepPost aR aM cB hH kK cC s
        { s with decoder := d_resp, reading := { s.reading with started := true } }
        s' held s0 s1 step d' i b3)
      (hres : res = (true, s'))

private def isStopClose : Option fictionet_proto_http1.http1.head.After → Bool
  | some .Close => true
  | _ => false

private theorem step_stop_close_eq (st : Option fictionet_proto_http1.http1.head.After) :
    (match st with
      | none => ok false
      | some a => match a with
        | .Next => ok false | .Tunnel => ok false | .Switched => ok false | .Close => ok true) =
    ok (isStopClose st) := by
  cases st with
  | none => rfl
  | some a => cases a <;> rfl

private theorem isStopClose_true_iff (st : Option fictionet_proto_http1.http1.head.After) :
    isStopClose st = true ↔ st = some .Close := by
  cases st with
  | none => simp [isStopClose]
  | some a => cases a <;> simp [isStopClose]

private theorem parse_step_disp_iff (s_step : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (held : Held B) (i : Usize) (d' : fictionet_proto_http1.http1.decoder.Decoder HEAD LINES)
    (step : fictionet_proto_http1.http1.decoder.Step) (b3 : Bool)
    (res : Bool × Http1 B H K C HEAD LINES PENDING USER WIRE) :
    (match step.event with
     | none => do
       let b4 ← match step.stop with
         | none => ok false
         | some a => match a with
           | .Next => ok false | .Tunnel => ok false | .Switched => ok false | .Close => ok true
       if b4 then do
         let self1 ← rules.Http1.gave_up aR aM cB hH kK cC
           { s_step with decoder := d', segment := some { held with «at» := i },
                         reading := { s_step.reading with
                           started := b3,
                           again := (core.option.Option.is_some step.event && core.option.Option.is_none step.stop) } }
         ok (true, self1)
       else noEvent ({ s_step with
           decoder := d', segment := some { held with «at» := i },
           reading := { s_step.reading with
             started := b3,
             again := (core.option.Option.is_some step.event && core.option.Option.is_none step.stop) } })
                   held.at (OctetsProofs.length held.bytes) step.consumed
     | some event => do
       let self1 ← rules.Http1.decoded aR aM cB hH kK cC
         { s_step with decoder := d', segment := some { held with «at» := i },
                       reading := { s_step.reading with
                         started := b3,
                         again := (core.option.Option.is_some step.event && core.option.Option.is_none step.stop) } }
         event held.at
       ok (true, self1)) = ok res ↔
    ∃ s', StepDispatchOutcome aR aM cB hH kK cC s_step s' held i d' step b3 ∧ res = (true, s') := by
  constructor
  · intro h
    cases hev : step.event with
    | none =>
      rw [hev] at h; simp only [step_stop_close_eq, bind_ok] at h
      cases hcl : isStopClose step.stop with
      | true =>
        rw [hcl] at h; simp only [↓reduceIte] at h; ok_simp h
        obtain ⟨s1, hgu, hres⟩ := h
        exact ⟨s1, .noneGaveUp hev ((isStopClose_true_iff _).mp hcl) (by rw [hev]; exact hgu), hres.symm⟩
      | false =>
        rw [hcl] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
        have hnc : step.stop ≠ some .Close := fun he => by
          have := (isStopClose_true_iff _).mpr he; rw [hcl] at this; cases this
        refine ⟨_, .noneStay hev hnc rfl, ?_⟩
        rw [hev]
        unfold noEvent at h
        unfold readStalled
        split at h <;> rename_i guard <;> simpa only [guard, Bool.false_eq_true, ↓reduceIte] using (ok_eq_ok.mp h).symm
    | some ev =>
      rw [hev] at h; dsimp only at h; ok_simp h
      obtain ⟨s1, hdec, hres⟩ := h
      exact ⟨s1, .someEvent ev hev (by rw [hev]; exact hdec), hres.symm⟩
  · intro ⟨s', hd, hres⟩
    cases hd with
    | noneStay hev hnc eq =>
      have hcl : isStopClose step.stop = false := by
        cases e : isStopClose step.stop
        · rfl
        · exact absurd ((isStopClose_true_iff _).mp e) hnc
      simp only [hev, step_stop_close_eq, bind_ok, hcl, Bool.false_eq_true, ↓reduceIte]
      rw [← hev, hres, eq]
      unfold noEvent readStalled
      split <;> rfl
    | noneGaveUp hev hcl hgu =>
      have hct : isStopClose step.stop = true := (isStopClose_true_iff _).mpr hcl
      simp only [hev, step_stop_close_eq, bind_ok, hct, ↓reduceIte]
      rw [← hev, hgu]; simp [hres]
    | someEvent ev hev hdec =>
      simp only [hev]; rw [← hev, hdec]; simp [hres]

private structure ReadMsgStepResult (s s_step : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (held : Held B) (res : Bool × Http1 B H K C HEAD LINES PENDING USER WIRE) where
  s' : Http1 B H K C HEAD LINES PENDING USER WIRE
  s0 : Slice U8
  s1 : Slice U8
  step : fictionet_proto_http1.http1.decoder.Step
  d' : fictionet_proto_http1.http1.decoder.Decoder HEAD LINES
  i : Usize
  b3 : Bool
  post : ReadMsgStepPost aR aM cB hH kK cC s s_step s' held s0 s1 step d' i b3
  hres : res = (true, s')

private theorem parse_step_run_iff (s s_step : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (held : Held B) (hseg : s.segment = some held) (len : Usize)
    (hlen : fictionet_core.byte_stream.octets.Octets.len aR held.bytes = ok len) (st0 : Bool) (hst0 : st0 = true)
    (res : Bool × Http1 B H K C HEAD LINES PENDING USER WIRE) :
    (do
      let s0 ← fictionet_core.byte_stream.octets.Octets.bytes aR held.bytes
      let s1 ← fields.tail s0 held.at
      let (step, d1) ← fictionet_proto_http1.http1.decoder.Decoder.step s_step.decoder s1
      let i ← held.at + step.consumed
      let b3 ← if core.option.Option.is_some step.stop = true then ok false else ok st0
      match step.event with
      | none => do
        let b4 ← match step.stop with
          | none => ok false
          | some a => match a with
            | .Next => ok false | .Tunnel => ok false | .Switched => ok false | .Close => ok true
        if b4 = true then do
          let self1 ← rules.Http1.gave_up aR aM cB hH kK cC
            { s_step with decoder := d1, segment := some { held with «at» := i },
                          reading := { s_step.reading with
                            started := b3,
                            again := (core.option.Option.is_some step.event && core.option.Option.is_none step.stop) } }
          ok (true, self1)
        else noEvent ({ s_step with
            decoder := d1, segment := some { held with «at» := i },
            reading := { s_step.reading with
              started := b3,
              again := (core.option.Option.is_some step.event && core.option.Option.is_none step.stop) } })
                    held.at len step.consumed
      | some event => do
        let self1 ← rules.Http1.decoded aR aM cB hH kK cC
          { s_step with decoder := d1, segment := some { held with «at» := i },
                        reading := { s_step.reading with
                          started := b3,
                          again := (core.option.Option.is_some step.event && core.option.Option.is_none step.stop) } }
          event held.at
        ok (true, self1)) = ok res ↔
    Nonempty (ReadMsgStepResult aR aM cB hH kK cC s s_step held res) := by
  rw [OctetsProofs.len_spec, ok_eq_ok] at hlen
  subst len
  subst hst0
  have hb3_eq : ∀ (st : Option fictionet_proto_http1.http1.head.After),
      (if core.option.Option.is_some st = true then ok false else ok true) =
      ok (core.option.Option.is_none st) := by
    intro st; cases st <;> rfl
  constructor
  · intro h
    obtain ⟨s0, hb0, h⟩ := bind_eq_ok.mp h
    obtain ⟨s1, htl, h⟩ := bind_eq_ok.mp h
    obtain ⟨⟨step, d1⟩, hstep, h⟩ := bind_eq_ok.mp h
    obtain ⟨i, hi, h⟩ := bind_eq_ok.mp h
    obtain ⟨b3, hb3, h⟩ := bind_eq_ok.mp h
    rw [hb3_eq, ok_eq_ok] at hb3
    subst hb3
    obtain ⟨s', hd, hres⟩ := (parse_step_disp_iff aR aM cB hH kK cC s_step held i d1 step _ res).mp h
    exact ⟨{ s' := s', s0 := s0, s1 := s1, step := step, d' := d1, i := i, b3 := _,
             post := { seg_eq := hseg, bytes0 := hb0, tail := htl, dec_step := hstep,
                       consumed_add := hi, b3_eq := rfl, disp := hd },
             hres := hres }⟩
  · intro ⟨r⟩
    rw [r.hres]
    have hb3' : (if core.option.Option.is_some r.step.stop = true then ok false else ok true) = ok r.b3 := by
      rw [r.post.b3_eq]; cases r.step.stop <;> rfl
    simp only [r.post.bytes0, r.post.tail, r.post.dec_step, r.post.consumed_add, hb3', bind_ok, uncurry_apply_pair]
    exact (parse_step_disp_iff aR aM cB hH kK cC s_step held r.i r.d' r.step r.b3 _).mpr
      ⟨r.s', r.post.disp, rfl⟩

private theorem read_message_guard_eq {α : Type} (ge again : Bool) (body rel : α) :
    (if ge = true then if again = true then body else rel else body) =
    (if (ge && !again) = true then rel else body) := by
  cases ge <;> cases again <;> rfl

/-- Exact two-way effect lemma for `rules.Http1.read_message`. -/
theorem read_message_iff (s : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (res : Bool × Http1 B H K C HEAD LINES PENDING USER WIRE) :
    rules.Http1.read_message aR aM cB hH kK cC s = ok res ↔
    ReadMessageRun aR aM cB hH kK cC s res := by
  have hst_upd : ∀ (s : Http1 B H K C HEAD LINES PENDING USER WIRE)
      (d : fictionet_proto_http1.http1.decoder.Decoder HEAD LINES)
      (held : Held B) (i : Usize) (b3 ag : Bool),
      ({ s with decoder := d, segment := some { held with «at» := i },
                reading := { s.reading with started := b3, again := ag } } :
        Http1 B H K C HEAD LINES PENDING USER WIRE) =
      ({ { s with decoder := d, reading := { s.reading with started := true } }
         with decoder := d, segment := some { held with «at» := i },
              reading := { { s.reading with started := true } with started := b3, again := ag } }) := by
    intros; rfl
  constructor
  · intro h
    unfold rules.Http1.read_message at h
    cases hseg : s.segment with
    | none => rw [hseg] at h; exact .eos hseg h
    | some held =>
      rw [hseg] at h; dsimp only at h; ok_simp h
      obtain ⟨len, hlen, h⟩ := h
      have hge_dec : ∀ {α : Type} (a b : α),
          (if held.at ≥ len then a else b) = (if decide (held.at ≥ len) = true then a else b) := by
        intro _ _ _; by_cases hc : held.at ≥ len <;> simp [hc]
      rw [hge_dec, read_message_guard_eq] at h
      by_cases hrel_c : (decide (held.at ≥ len) && !s.reading.again) = true
      · rw [hrel_c] at h; simp only [↓reduceIte] at h
        simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hrel_c
        exact .release held len hseg hlen hrel_c.1 hrel_c.2 h
      · have hguard : ¬ (held.at ≥ len) ∨ s.reading.again = true := by
          cases hag : s.reading.again
          · left; intro hge; apply hrel_c; simp [hge, hag]
          · right; rfl
        simp only [hrel_c] at h
        cases hst : s.reading.started with
        | true =>
          rw [hst] at h; simp only [↓reduceIte] at h
          have h' : (do
            let s0 ← fictionet_core.byte_stream.octets.Octets.bytes aR held.bytes
            let s1 ← fields.tail s0 held.at
            let (step, d1) ← fictionet_proto_http1.http1.decoder.Decoder.step s.decoder s1
            let i ← held.at + step.consumed
            let b3 ← if core.option.Option.is_some step.stop = true then ok false else ok true
            match step.event with
            | none => do
              let b4 ← match step.stop with
                | none => ok false
                | some a => match a with
                  | .Next => ok false | .Tunnel => ok false | .Switched => ok false | .Close => ok true
              if b4 = true then do
                let self1 ← rules.Http1.gave_up aR aM cB hH kK cC
                  { s with decoder := d1, segment := some { held with «at» := i },
                           reading := { s.reading with
                             started := b3,
                             again := (core.option.Option.is_some step.event && core.option.Option.is_none step.stop) } }
                ok (true, self1)
              else noEvent ({ s with
                  decoder := d1, segment := some { held with «at» := i },
                  reading := { s.reading with
                    started := b3,
                    again := (core.option.Option.is_some step.event && core.option.Option.is_none step.stop) } })
                          held.at len step.consumed
            | some event => do
              let self1 ← rules.Http1.decoded aR aM cB hH kK cC
                { s with decoder := d1, segment := some { held with «at» := i },
                         reading := { s.reading with
                           started := b3,
                           again := (core.option.Option.is_some step.event && core.option.Option.is_none step.stop) } }
                event held.at
              ok (true, self1)) = ok res := by
            exact h
          obtain ⟨r⟩ := (parse_step_run_iff aR aM cB hH kK cC s s held hseg len hlen true rfl res).mp h'
          exact .stepped held len hseg hlen hguard hst r.s' r.s0 r.s1 r.step r.d' r.i r.b3 r.post r.hres
        | false =>
          rw [hst] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
          split at h
          · rename_i hsrv
            obtain ⟨d0, hd0, h⟩ := Http1EngineLengthBody.bind_eq_ok.mp h
            obtain ⟨r⟩ := (parse_step_run_iff aR aM cB hH kK cC s
              { s with decoder := d0, reading := { s.reading with started := true } }
              held hseg len hlen true rfl res).mp h
            exact .startedServer held len hseg hlen hguard hst hsrv d0 hd0
              r.s' r.s0 r.s1 r.step r.d' r.i r.b3 r.post r.hres
          · rename_i hcl0
            have hsrv : s.server = false := by simpa using hcl0
            obtain ⟨o, ho, h⟩ := Http1EngineLengthBody.bind_eq_ok.mp h
            cases o with
            | none =>
              dsimp only at h; ok_simp h; obtain ⟨s1, hextra, hres⟩ := h
              exact .extra held len s1 hseg hlen hguard hst hsrv ho hextra hres.symm
            | some exchange =>
              dsimp only at h
              obtain ⟨d_resp, hd_resp, h⟩ := Http1EngineLengthBody.bind_eq_ok.mp h
              obtain ⟨r⟩ := (parse_step_run_iff aR aM cB hH kK cC s
                { s with decoder := d_resp, reading := { s.reading with started := true } }
                held hseg len hlen true rfl res).mp h
              exact .startedClient held len hseg hlen hguard hst hsrv exchange ho d_resp hd_resp
                r.s' r.s0 r.s1 r.step r.d' r.i r.b3 r.post r.hres
  · intro h
    unfold rules.Http1.read_message
    have hge_dec : ∀ {α : Type} {held : Held B} {len : Usize} (a b : α),
        (if held.at ≥ len then a else b) = (if decide (held.at ≥ len) = true then a else b) := by
      intro _ held len _ _; by_cases hc : held.at ≥ len <;> simp [hc]
    cases h with
    | eos hseg heos => rw [hseg]; exact heos
    | release held len hseg hlen hge hnag hrel =>
      rw [hseg]; dsimp only; rw [hlen]; simp only [bind_ok, hge_dec, read_message_guard_eq]
      simp only [hge, decide_true, hnag, Bool.not_false, Bool.and_self, ↓reduceIte]
      exact hrel
    | extra held len s1 hseg hlen hguard hsf hcl hold hextra hres =>
      have hnc : (decide (held.at ≥ len) && !s.reading.again) = false := by
        rcases hguard with hlt | hag <;> simp [*]
      rw [hseg]; dsimp only; rw [hlen]
      simp only [bind_ok, hge_dec, read_message_guard_eq, hnc, Bool.false_eq_true, ↓reduceIte, hsf, hcl]
      rw [hold]; simp only [bind_ok]; rw [hextra]; simp [hres]
    | stepped held len hseg hlen hguard hst s' s0 s1 step d' i b3 hpost hres =>
      have hnc : (decide (held.at ≥ len) && !s.reading.again) = false := by
        rcases hguard with hlt | hag <;> simp [*]
      rw [hseg]; dsimp only; rw [hlen]
      simp only [bind_ok, hge_dec, read_message_guard_eq, hnc, Bool.false_eq_true, ↓reduceIte, hst]
      exact (parse_step_run_iff aR aM cB hH kK cC s s held hseg len hlen true rfl res).mpr
        ⟨{ s' := s', s0 := s0, s1 := s1, step := step, d' := d', i := i, b3 := b3, post := hpost, hres := hres }⟩
    | startedServer held len hseg hlen hguard hsf hsrv d0 hd0 s' s0 s1 step d' i b3 hpost hres =>
      have hnc : (decide (held.at ≥ len) && !s.reading.again) = false := by
        rcases hguard with hlt | hag <;> simp [*]
      have hite_s : ∀ {α : Type} (a b : α), (if s.server = true then a else b) = a := fun a b => by
        simp [hsrv]
      rw [hseg]; dsimp only; rw [hlen]
      simp only [bind_ok, hge_dec, read_message_guard_eq, hnc, Bool.false_eq_true, ↓reduceIte, hsf, hite_s]
      rw [hd0]; simp only [bind_ok]
      exact (parse_step_run_iff aR aM cB hH kK cC s
        { s with decoder := d0, reading := { s.reading with started := true } }
        held hseg len hlen true rfl res).mpr
        ⟨{ s' := s', s0 := s0, s1 := s1, step := step, d' := d', i := i, b3 := b3, post := hpost, hres := hres }⟩
    | startedClient held len hseg hlen hguard hsf hcl exchange ho d_resp hd_resp s' s0 s1 step d' i b3 hpost hres =>
      have hnc : (decide (held.at ≥ len) && !s.reading.again) = false := by
        rcases hguard with hlt | hag <;> simp [*]
      have hite_c : ∀ {α : Type} (a b : α), (if s.server = true then a else b) = b := fun a b => by
        simp [hcl]
      rw [hseg]; dsimp only; rw [hlen]
      simp only [bind_ok, hge_dec, read_message_guard_eq, hnc, Bool.false_eq_true, ↓reduceIte, hsf, hite_c]
      rw [ho]; simp only [bind_ok]; rw [hd_resp]; simp only [bind_ok]
      exact (parse_step_run_iff aR aM cB hH kK cC s
        { s with decoder := d_resp, reading := { s.reading with started := true } }
        held hseg len hlen true rfl res).mpr
        ⟨{ s' := s', s0 := s0, s1 := s1, step := step, d' := d', i := i, b3 := b3, post := hpost, hres := hres }⟩

/-- Unified outcome of `rules.Http1.read_message`. -/
inductive ReadMessageOutcome (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (b : Bool) : Prop where
  | eos (hseg : s.segment = none)
      (heos : rules.Http1.end_of_stream aR aM cB hH kK cC s = ok (b, s'))
  | released (spent : s.reading.again = false) (hrel : ReleaseSegmentOutcome s s')
  | extra (hcl : s.server = false) (hsf : s.reading.started = false)
      (hcl_call : rules.Http1.close aR aM cB hH kK cC s = ok s')
  | stepped (hst : s.reading.started = true) (held : Held B) (s0 s1 : Slice U8)
      (step : fictionet_proto_http1.http1.decoder.Step)
      (d' : fictionet_proto_http1.http1.decoder.Decoder HEAD LINES) (i : Usize) (b3 : Bool)
      (h : ReadMsgStepPost aR aM cB hH kK cC s s s' held s0 s1 step d' i b3)
  | startedServer (hsrv : s.server = true) (hsf : s.reading.started = false) (held : Held B)
      (len : Usize) (hlen : fictionet_core.byte_stream.octets.Octets.len aR held.bytes = ok len)
      (hguard : ¬ (held.at ≥ len) ∨ s.reading.again = true)
      (d0 : fictionet_proto_http1.http1.decoder.Decoder HEAD LINES)
      (hd0 : fictionet_proto_http1.http1.decoder.Decoder.impl.request s.decoder = ok d0)
      (s0 s1 : Slice U8) (step : fictionet_proto_http1.http1.decoder.Step)
      (d' : fictionet_proto_http1.http1.decoder.Decoder HEAD LINES) (i : Usize) (b3 : Bool)
      (h : ReadMsgStepPost aR aM cB hH kK cC s
        { s with decoder := d0, reading := { s.reading with started := true } }
        s' held s0 s1 step d' i b3)
  | startedClient (hcl : s.server = false) (hsf : s.reading.started = false) (held : Held B)
      (exchange : connection.Info) (ho : connection.Rules.oldest s.rules = ok (some exchange))
      (d_resp : fictionet_proto_http1.http1.decoder.Decoder HEAD LINES)
      (hd_resp : fictionet_proto_http1.http1.decoder.Decoder.impl.response s.decoder exchange.asked = ok d_resp)
      (s0 s1 : Slice U8) (step : fictionet_proto_http1.http1.decoder.Step)
      (d' : fictionet_proto_http1.http1.decoder.Decoder HEAD LINES) (i : Usize) (b3 : Bool)
      (h : ReadMsgStepPost aR aM cB hH kK cC s
        { s with decoder := d_resp, reading := { s.reading with started := true } }
        s' held s0 s1 step d' i b3)

theorem read_message_effect (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE) (b : Bool)
    (h : rules.Http1.read_message aR aM cB hH kK cC s = ok (b, s')) :
    ReadMessageOutcome aR aM cB hH kK cC s s' b := by
  cases (read_message_iff aR aM cB hH kK cC s (b, s')).mp h with
  | eos hseg heos => exact .eos hseg heos
  | release _ _ _ _ _ spent hrel =>
    exact .released spent (http1_release_segment_effect aR aM cB hH kK cC s s' false b hrel)
  | extra _ _ s1 _ _ _ hsf hcl _ hextra hres =>
    simp only [Prod.mk.injEq] at hres; obtain ⟨-, rfl⟩ := hres
    exact .extra hcl hsf (extra_effect aR aM cB hH kK cC s s' hextra)
  | stepped held _ _ _ _ hst s1 s0 s1_sl step d' i b3 hp hres =>
    simp only [Prod.mk.injEq] at hres; obtain ⟨-, rfl⟩ := hres
    exact .stepped hst held s0 s1_sl step d' i b3 hp
  | startedServer held len _ hlen hguard hsf hsrv d0 hd0 s1 s0 s1_sl step d' i b3 hp hres =>
    simp only [Prod.mk.injEq] at hres; obtain ⟨-, rfl⟩ := hres
    exact .startedServer hsrv hsf held len hlen hguard d0 hd0 s0 s1_sl step d' i b3 hp
  | startedClient held _ _ _ _ hsf hcl exchange ho d_resp hd_resp s1 s0 s1_sl step d' i b3 hp hres =>
    simp only [Prod.mk.injEq] at hres; obtain ⟨-, rfl⟩ := hres
    exact .startedClient hcl hsf held exchange ho d_resp hd_resp s0 s1_sl step d' i b3 hp

/-- Outcome of `rules.Http1.read_message` on a server state. -/
inductive ReadMessageServerOutcome (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (b : Bool) : Prop where
  | eos (hseg : s.segment = none)
      (heos : rules.Http1.end_of_stream aR aM cB hH kK cC s = ok (b, s'))
  | released (held : Held B) (len : Usize) (hseg : s.segment = some held)
      (hlen : fictionet_core.byte_stream.octets.Octets.len aR held.bytes = ok len)
      (hge : held.at ≥ len) (hnag : s.reading.again = false) (hrel : ReleaseSegmentOutcome s s')
  | stepped (hst : s.reading.started = true) (held : Held B) (len : Usize)
      (hlen : fictionet_core.byte_stream.octets.Octets.len aR held.bytes = ok len)
      (guard : ¬ (held.at ≥ len) ∨ s.reading.again = true) (s0 s1 : Slice U8)
      (step : fictionet_proto_http1.http1.decoder.Step)
      (d' : fictionet_proto_http1.http1.decoder.Decoder HEAD LINES) (i : Usize) (b3 : Bool)
      (h : ReadMsgStepPost aR aM cB hH kK cC s s s' held s0 s1 step d' i b3)
  | startedStepped (hsf : s.reading.started = false) (held : Held B) (len : Usize)
      (hlen : fictionet_core.byte_stream.octets.Octets.len aR held.bytes = ok len)
      (hlt : ¬ (held.at ≥ len))
      (d0 : fictionet_proto_http1.http1.decoder.Decoder HEAD LINES)
      (hd0 : fictionet_proto_http1.http1.decoder.Decoder.impl.request s.decoder = ok d0)
      (s0 s1 : Slice U8) (step : fictionet_proto_http1.http1.decoder.Step)
      (d' : fictionet_proto_http1.http1.decoder.Decoder HEAD LINES) (i : Usize) (b3 : Bool)
      (h : ReadMsgStepPost aR aM cB hH kK cC s
        { s with decoder := d0, reading := { s.reading with started := true } }
        s' held s0 s1 step d' i b3)

theorem read_message_server_effect (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (hsrv : s.server = true) (hags : s.reading.again = true → s.reading.started = true) (b : Bool)
    (h : rules.Http1.read_message aR aM cB hH kK cC s = ok (b, s')) :
    ReadMessageServerOutcome aR aM cB hH kK cC s s' b := by
  cases (read_message_iff ..).mp h with
  | eos hseg heos => exact .eos hseg heos
  | release held len seg size ge off rel =>
    exact .released held len seg size ge off (http1_release_segment_effect aR aM cB hH kK cC s s' false b rel)
  | extra _ _ _ _ _ _ _ hcl => rw [hsrv] at hcl; cases hcl
  | stepped held len _ hlen guard hst last s0 s1 step d' i b3 hp eq =>
    have same := (Prod.mk.inj eq).2; subst last
    exact .stepped hst held len hlen guard s0 s1 step d' i b3 hp
  | startedServer held len _ hlen hguard hsf _ d0 hd0 last s0 s1 step d' i b3 hp eq =>
    have same := (Prod.mk.inj eq).2; subst last
    have hlt : ¬ (held.at ≥ len) := by
      rcases hguard with hlt | hag
      · exact hlt
      · have := hags hag; rw [hsf] at this; cases this
    exact .startedStepped hsf held len hlen hlt d0 hd0 s0 s1 step d' i b3 hp
  | startedClient _ _ _ _ _ _ hcl => rw [hsrv] at hcl; cases hcl

/-- Outcome of `rules.Http1.read_message` on a client state. -/
inductive ReadMessageClientOutcome (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (b : Bool) : Prop where
  | eos (hseg : s.segment = none)
      (heos : rules.Http1.end_of_stream aR aM cB hH kK cC s = ok (b, s'))
  | released (spent : s.reading.again = false) (hrel : ReleaseSegmentOutcome s s')
  | extra (hsf : s.reading.started = false)
      (hcl : rules.Http1.close aR aM cB hH kK cC s = ok s')
  | stepped (hst : s.reading.started = true) (held : Held B) (s0 s1 : Slice U8)
      (step : fictionet_proto_http1.http1.decoder.Step)
      (d' : fictionet_proto_http1.http1.decoder.Decoder HEAD LINES) (i : Usize) (b3 : Bool)
      (h : ReadMsgStepPost aR aM cB hH kK cC s s s' held s0 s1 step d' i b3)
  | startedStepped (hsf : s.reading.started = false) (held : Held B)
      (exchange : connection.Info) (ho : connection.Rules.oldest s.rules = ok (some exchange))
      (d_resp : fictionet_proto_http1.http1.decoder.Decoder HEAD LINES)
      (hd_resp : fictionet_proto_http1.http1.decoder.Decoder.impl.response s.decoder exchange.asked = ok d_resp)
      (s0 s1 : Slice U8) (step : fictionet_proto_http1.http1.decoder.Step)
      (d' : fictionet_proto_http1.http1.decoder.Decoder HEAD LINES) (i : Usize) (b3 : Bool)
      (h : ReadMsgStepPost aR aM cB hH kK cC s
        { s with decoder := d_resp, reading := { s.reading with started := true } }
        s' held s0 s1 step d' i b3)

theorem read_message_client_effect (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (hcl : s.server = false) (b : Bool)
    (h : rules.Http1.read_message aR aM cB hH kK cC s = ok (b, s')) :
    ReadMessageClientOutcome aR aM cB hH kK cC s s' b := by
  match read_message_effect aR aM cB hH kK cC s s' b h with
  | .eos hseg heos => exact .eos hseg heos
  | .released spent hrel => exact .released spent hrel
  | .extra _ hsf hcl_call => exact .extra hsf hcl_call
  | .stepped hst held s0 s1 step d' i b3 hp => exact .stepped hst held s0 s1 step d' i b3 hp
  | .startedServer hsrv .. => rw [hcl] at hsrv; cases hsrv
  | .startedClient _ hsf held exchange ho d_resp hd_resp s0 s1 step d' i b3 hp =>
    exact .startedStepped hsf held exchange ho d_resp hd_resp s0 s1 step d' i b3 hp

end ReadMessageEffect

end Http1EngineRuns
