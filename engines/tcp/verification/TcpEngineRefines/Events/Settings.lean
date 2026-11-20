import TcpEngineRefines.Events.Keeps
import TcpEngineRefines.Timers.SetDeadline
import TcpEngineRefines.Timers.Later

/-! # Connection settings (RFC 9293 sections 3.7.4, 3.8.3, 3.8.4, 3.9.1 and 3.9.2)

Seven command cores against `TcpSpec.stepCore`, from `Mid` with no
released or staged effects, to the spec's updated TCB and staged answer.

- Nagle changes the small-segment policy (section 3.7.4).
- User timeout sets the application deadline (section 3.8.3). The engine
  caps its stored deadline at `2^63`; `storedRow` relates that exact cap.
- Keep-alive changes its policy and clears its timer and probe count,
  or reports invalid parameters (section 3.8.4).
- Reports sets both error and delivery reporting (sections 3.9.1 and 3.10.6).
- TOS, TTL and source route set the IP parameters (sections 3.9.1 and
  3.9.2). Source route is accepted only in CLOSED or LISTEN.
-/

open Aeneas Aeneas.Std Result
open fictionet_engine_tcp fictionet_core

namespace TcpEngineRefines

variable {B S : Type} {SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER : Usize}

theorem set_nagle_core (W : World B S)
    {s : TcpConnection B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER} {a : TcpSpec.Shell}
    {t : TcpSpec.Tcb} (c : TcpSpec.Choice) (mid : Mid W s a t [] []) (on : Bool) :
    ∃ s', rules.TcpConnection.command_core W.asRef W.asMut W.clone W.services s (.SetNagle on) =
        ok ((TcpSpec.stepCore t c (.setNagle on)).2.2, s') ∧
      Mid W s' a (TcpSpec.stepCore t c (.setNagle on)).1 (TcpSpec.releasedBy t c (.setNagle on))
        (TcpSpec.stepCore t c (.setNagle on)).2.1 := by
  have r := mid.body.tcb
  have r' : TcbRel { s.tcb with nagle := on } { t with nagle := on } :=
    { r with nagle := rfl }
  have k : Keeps t { t with nagle := on } := by constructor <;> rfl
  obtain ⟨s', hp, -, m⟩ := push_fx_mid W
    (mid_tcb mid r' k (SendShape.keep k rfl)) (.Notice .Ok) (by simp) (by intro p h; cases h)
  refine ⟨s', ?_, ?_⟩
  · simp only [rules.TcpConnection.command_core, rules.TcpConnection.set_nagle, rules.TcpConnection.tell, hp,
      bind_ok, TcpSpec.stepCore]
  · simpa only [TcpSpec.stepCore, TcpSpec.releasedBy, List.nil_append, effect, notice] using m

theorem set_reports_core (W : World B S)
    {s : TcpConnection B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER} {a : TcpSpec.Shell}
    {t : TcpSpec.Tcb} (c : TcpSpec.Choice) (mid : Mid W s a t [] []) (on : Bool) :
    ∃ s', rules.TcpConnection.command_core W.asRef W.asMut W.clone W.services s (.SetReports on) =
        ok ((TcpSpec.stepCore t c (.setReports on)).2.2, s') ∧
      Mid W s' a (TcpSpec.stepCore t c (.setReports on)).1 (TcpSpec.releasedBy t c (.setReports on))
        (TcpSpec.stepCore t c (.setReports on)).2.1 := by
  have r := mid.body.tcb
  have r' : TcbRel { s.tcb with report_errors := on, report_delivery := on } { t with reportErrors := on, reportDelivery := on } :=
    { r with reportErrors := rfl, reportDelivery := rfl }
  have k : Keeps t { t with reportErrors := on, reportDelivery := on } := by constructor <;> rfl
  obtain ⟨s', hp, -, m⟩ := push_fx_mid W
    (mid_tcb mid r' k (SendShape.keep k rfl)) (.Notice .Ok) (by simp) (by intro p h; cases h)
  refine ⟨s', ?_, ?_⟩
  · simp only [rules.TcpConnection.command_core, rules.TcpConnection.set_reports, rules.TcpConnection.tell, hp,
      bind_ok, TcpSpec.stepCore]
  · simpa only [TcpSpec.stepCore, TcpSpec.releasedBy, List.nil_append, effect, notice] using m

theorem set_diffserv_core (W : World B S)
    {s : TcpConnection B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER} {a : TcpSpec.Shell}
    {t : TcpSpec.Tcb} (c : TcpSpec.Choice) (mid : Mid W s a t [] []) (value : U8) :
    ∃ s', rules.TcpConnection.command_core W.asRef W.asMut W.clone W.services s (.SetDiffserv value) =
        ok ((TcpSpec.stepCore t c (.setDiffserv (byte value))).2.2, s') ∧
      Mid W s' a (TcpSpec.stepCore t c (.setDiffserv (byte value))).1 (TcpSpec.releasedBy t c (.setDiffserv (byte value)))
        (TcpSpec.stepCore t c (.setDiffserv (byte value))).2.1 := by
  have r := mid.body.tcb
  have hb : (byte value).toNat = value.val := by
    have bounds := value.hBounds
    simp only [UScalarTy.numBits] at bounds
    simp only [byte, UInt8.toNat_ofNat']
    omega
  have test : (value < 64#u8) = ((byte value).toNat < 64) := by
    rw [hb]
    rfl
  by_cases six : (byte value).toNat < 64
  · have r' : TcbRel { s.tcb with diffserv := value } { t with diffserv := byte value } :=
      { r with diffserv := hb.symm }
    have k : Keeps t { t with diffserv := byte value } := by constructor <;> rfl
    obtain ⟨s', hp, -, m⟩ := push_fx_mid W
      (mid_tcb mid r' k (SendShape.keep k rfl)) (.Notice .Ok) (by simp) (by intro p h; cases h)
    have lt : value < 64#u8 := by rw [test]; exact six
    refine ⟨s', ?_, ?_⟩
    · simp only [rules.TcpConnection.command_core, rules.TcpConnection.set_diffserv, lt, ↓reduceIte, rules.TcpConnection.tell,
        hp, bind_ok, TcpSpec.stepCore, six]
    · simpa only [TcpSpec.stepCore, six, ↓reduceIte, TcpSpec.releasedBy, List.nil_append,
        effect, notice] using m
  · obtain ⟨s', hp, -, m⟩ := push_fx_mid W mid (.Notice (.Error .Invalid)) (by simp)
      (by intro p h; cases h)
    have nlt : ¬ value < 64#u8 := by rw [test]; exact six
    refine ⟨s', ?_, ?_⟩
    · simp only [rules.TcpConnection.command_core, rules.TcpConnection.set_diffserv, nlt, ↓reduceIte, rules.TcpConnection.fail,
        rules.TcpConnection.tell, hp, bind_ok, TcpSpec.stepCore, six]
    · simpa only [TcpSpec.stepCore, six, ↓reduceIte, TcpSpec.releasedBy, List.nil_append,
        effect, notice, error] using m

theorem set_ttl_core (W : World B S)
    {s : TcpConnection B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER} {a : TcpSpec.Shell}
    {t : TcpSpec.Tcb} (c : TcpSpec.Choice) (mid : Mid W s a t [] []) (value : U8) :
    ∃ s', rules.TcpConnection.command_core W.asRef W.asMut W.clone W.services s (.SetTtl value) =
        ok ((TcpSpec.stepCore t c (.setTtl (byte value))).2.2, s') ∧
      Mid W s' a (TcpSpec.stepCore t c (.setTtl (byte value))).1 (TcpSpec.releasedBy t c (.setTtl (byte value)))
        (TcpSpec.stepCore t c (.setTtl (byte value))).2.1 := by
  have r := mid.body.tcb
  have r' : TcbRel { s.tcb with ttl := value } { t with ttl := byte value } :=
    { r with
      ttl := by
        have bounds := value.hBounds
        simp only [UScalarTy.numBits] at bounds
        simp only [byte, UInt8.toNat_ofNat']
        omega }
  have k : Keeps t { t with ttl := byte value } := by constructor <;> rfl
  obtain ⟨s', hp, -, m⟩ := push_fx_mid W
    (mid_tcb mid r' k (SendShape.keep k rfl)) (.Notice .Ok) (by simp) (by intro p h; cases h)
  refine ⟨s', ?_, ?_⟩
  · simp only [rules.TcpConnection.command_core, rules.TcpConnection.set_ttl, rules.TcpConnection.tell, hp,
      bind_ok, TcpSpec.stepCore]
  · simpa only [TcpSpec.stepCore, TcpSpec.releasedBy, List.nil_append, effect, notice] using m

theorem set_user_timeout_core (W : World B S)
    {s : TcpConnection B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER} {a : TcpSpec.Shell}
    {t : TcpSpec.Tcb} (c : TcpSpec.Choice) (mid : Mid W s a t [] []) (duration : U64) :
    ∃ s', rules.TcpConnection.command_core W.asRef W.asMut W.clone W.services s (.SetUserTimeout duration) =
        ok ((TcpSpec.stepCore t c (.setUserTimeout duration.val)).2.2, s') ∧
      Mid W s' a (TcpSpec.stepCore t c (.setUserTimeout duration.val)).1 (TcpSpec.releasedBy t c (.setUserTimeout duration.val))
        (TcpSpec.stepCore t c (.setUserTimeout duration.val)).2.1 := by
  have r := mid.body.tcb
  obtain ⟨at', hat, hatv⟩ := later_spec s.tcb.now duration
  obtain ⟨tt, htt, inv, rows⟩ := set_deadline_spec s.tcb r.table
    control.APPLICATION (by unfold control.APPLICATION; decide) (some at')
  let tc := { s.tcb with timers := tt }
  let t' := { t with applicationDeadline := some (t.now + duration.val) }
  have other (n : Nat) (hn : n ≠ control.APPLICATION.val) : row tc n = row s.tcb n := by
    simp only [row, tc, rows, hn, ↓reduceIte]
  have r' : TcbRel tc t' :=
    { r with
      table := inv
      application := by
        unfold storedRow row
        simp only [tc, rows, ↓reduceIte, Option.map_some, t', hatv, r.now]
      pending := by
        rw [show row tc control.PENDING.val = row s.tcb control.PENDING.val from
          other _ (by unfold control.PENDING control.APPLICATION; decide)]
        exact r.pending
      timeWait := by
        rw [show row tc control.TIME_WAIT.val = row s.tcb control.TIME_WAIT.val from
          other _ (by unfold control.TIME_WAIT control.APPLICATION; decide)]
        exact r.timeWait
      retransmit := by
        rw [show row tc control.RETRANSMIT.val = row s.tcb control.RETRANSMIT.val from
          other _ (by unfold control.RETRANSMIT control.APPLICATION; decide)]
        exact r.retransmit
      ackDue := by
        rw [show row tc control.ACK_DUE.val = row s.tcb control.ACK_DUE.val from
          other _ (by unfold control.ACK_DUE control.APPLICATION; decide)]
        exact r.ackDue
      probe := by
        rw [show row tc control.PROBE.val = row s.tcb control.PROBE.val from
          other _ (by unfold control.PROBE control.APPLICATION; decide)]
        exact r.probe
      override := by
        rw [show row tc control.OVERRIDE.val = row s.tcb control.OVERRIDE.val from
          other _ (by unfold control.OVERRIDE control.APPLICATION; decide)]
        exact r.override
      keep := by
        rw [show row tc control.KEEP.val = row s.tcb control.KEEP.val from
          other _ (by unfold control.KEEP control.APPLICATION; decide)]
        exact r.keep }
  have k : Keeps t t' := by constructor <;> rfl
  obtain ⟨s', hp, -, m⟩ := push_fx_mid W
    (mid_tcb mid r' k (SendShape.keep k rfl)) (.Notice .Ok) (by simp) (by intro p h; cases h)
  refine ⟨s', ?_, ?_⟩
  · simp only [rules.TcpConnection.command_core, rules.TcpConnection.set_user_timeout, hat, htt,
      bind_ok, rules.TcpConnection.tell, tc, hp, TcpSpec.stepCore]
  · simpa only [TcpSpec.stepCore, TcpSpec.releasedBy, List.nil_append, effect, notice, t'] using m

theorem set_keep_alive_core (W : World B S)
    {s : TcpConnection B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER} {a : TcpSpec.Shell}
    {t : TcpSpec.Tcb} (c : TcpSpec.Choice) (mid : Mid W s a t [] []) (on : Bool)
    (idle interval limit : U64) :
    ∃ s', rules.TcpConnection.command_core W.asRef W.asMut W.clone W.services s (.SetKeepAlive on idle interval limit) =
        ok ((TcpSpec.stepCore t c (.setKeepAlive on idle.val interval.val limit.val)).2.2, s') ∧
      Mid W s' a (TcpSpec.stepCore t c (.setKeepAlive on idle.val interval.val limit.val)).1 (TcpSpec.releasedBy t c (.setKeepAlive on idle.val interval.val limit.val))
        (TcpSpec.stepCore t c (.setKeepAlive on idle.val interval.val limit.val)).2.1 := by
  have r := mid.body.tcb
  have test : (((0#u64 < idle) && (0#u64 < interval)) && (2#u64 ≤ limit)) =
      decide (0 < idle.val ∧ 0 < interval.val ∧ 2 ≤ limit.val) := by
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    change ((0 < idle.val ∧ 0 < interval.val) ∧ 2 ≤ limit.val) ↔ _
    omega
  by_cases valid : 0 < idle.val ∧ 0 < interval.val ∧ 2 ≤ limit.val
  · let tc := { s.tcb with
        keep_alive := on, keep_idle := idle, keep_interval := interval, keep_limit := limit }
    let t' := { t with
        keepAlive := on, keepIdle := idle.val, keepInterval := interval.val,
        keepLimit := limit.val, keepAt := none, keepProbes := 0 }
    obtain ⟨tt, htt, inv, rows⟩ := set_deadline_spec tc r.table
      control.KEEP (by unfold control.KEEP; decide) none
    have other (n : Nat) (hn : n ≠ control.KEEP.val) :
        row { tc with timers := tt, keep_probes := 0#u64 } n = row s.tcb n := by
      simp only [row, rows, hn, ↓reduceIte, tc]
    have r' : TcbRel { tc with timers := tt, keep_probes := 0#u64 } t' :=
      { r with
        table := inv
        keepAlive := rfl
        keepIdle := rfl
        keepInterval := rfl
        keepLimit := rfl
        keepProbes := rfl
        keep := by
          unfold storedRow row
          simp only [rows, ↓reduceIte, t', Option.map_none]
        pending := by
          rw [show row { tc with timers := tt, keep_probes := 0#u64 } control.PENDING.val =
              row s.tcb control.PENDING.val from
            other _ (by unfold control.PENDING control.KEEP; decide)]
          exact r.pending
        application := by
          rw [show row { tc with timers := tt, keep_probes := 0#u64 } control.APPLICATION.val =
              row s.tcb control.APPLICATION.val from
            other _ (by unfold control.APPLICATION control.KEEP; decide)]
          exact r.application
        timeWait := by
          rw [show row { tc with timers := tt, keep_probes := 0#u64 } control.TIME_WAIT.val =
              row s.tcb control.TIME_WAIT.val from
            other _ (by unfold control.TIME_WAIT control.KEEP; decide)]
          exact r.timeWait
        retransmit := by
          rw [show row { tc with timers := tt, keep_probes := 0#u64 } control.RETRANSMIT.val =
              row s.tcb control.RETRANSMIT.val from
            other _ (by unfold control.RETRANSMIT control.KEEP; decide)]
          exact r.retransmit
        ackDue := by
          rw [show row { tc with timers := tt, keep_probes := 0#u64 } control.ACK_DUE.val =
              row s.tcb control.ACK_DUE.val from
            other _ (by unfold control.ACK_DUE control.KEEP; decide)]
          exact r.ackDue
        probe := by
          rw [show row { tc with timers := tt, keep_probes := 0#u64 } control.PROBE.val =
              row s.tcb control.PROBE.val from
            other _ (by unfold control.PROBE control.KEEP; decide)]
          exact r.probe
        override := by
          rw [show row { tc with timers := tt, keep_probes := 0#u64 } control.OVERRIDE.val =
              row s.tcb control.OVERRIDE.val from
            other _ (by unfold control.OVERRIDE control.KEEP; decide)]
          exact r.override }
    have k : Keeps t t' := by constructor <;> rfl
    obtain ⟨s', hp, -, m⟩ := push_fx_mid W
      (mid_tcb mid r' k (SendShape.keep k rfl)) (.Notice .Ok) (by simp) (by intro p h; cases h)
    dsimp only [tc] at htt hp
    refine ⟨s', ?_, ?_⟩
    · simp only [rules.TcpConnection.command_core, rules.TcpConnection.set_keep_alive, test, valid,
        and_self, decide_true, ↓reduceIte, htt, bind_ok, rules.TcpConnection.tell, hp, TcpSpec.stepCore]
    · simpa only [TcpSpec.stepCore, valid, and_self, ↓reduceIte, TcpSpec.releasedBy,
        List.nil_append, effect, notice, t'] using m
  · obtain ⟨s', hp, -, m⟩ := push_fx_mid W mid (.Notice (.Error .Invalid)) (by simp) (by intro p h; cases h)
    refine ⟨s', ?_, ?_⟩
    · simp only [rules.TcpConnection.command_core, rules.TcpConnection.set_keep_alive, test, valid,
        decide_false, Bool.false_eq_true, ↓reduceIte, rules.TcpConnection.fail, rules.TcpConnection.tell,
        hp, bind_ok, TcpSpec.stepCore]
    · simpa only [TcpSpec.stepCore, valid, ↓reduceIte, TcpSpec.releasedBy,
        List.nil_append, effect, notice, error] using m

theorem set_source_route_core (W : World B S)
    {s : TcpConnection B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER} {a : TcpSpec.Shell}
    {t : TcpSpec.Tcb} (c : TcpSpec.Choice) (mid : Mid W s a t [] []) (r : types.Route) :
    ∃ s', rules.TcpConnection.command_core W.asRef W.asMut W.clone W.services s (.SetSourceRoute r) =
        ok ((TcpSpec.stepCore t c (.setSourceRoute (route r))).2.2, s') ∧
      Mid W s' a (TcpSpec.stepCore t c (.setSourceRoute (route r))).1 (TcpSpec.releasedBy t c (.setSourceRoute (route r)))
        (TcpSpec.stepCore t c (.setSourceRoute (route r))).2.1 := by
  have rel := mid.body.tcb
  have closed : types.State.Insts.CoreCmpPartialEqState.eq s.tcb.state .Closed =
      ok (decide (t.state = .closed)) := state_is rel.state
  have listen : types.State.Insts.CoreCmpPartialEqState.eq s.tcb.state .Listen =
      ok (decide (t.state = .listen)) := state_is rel.state
  by_cases allowed : t.state = .closed ∨ t.state = .listen
  · have r' : TcbRel { s.tcb with source_route := some r, route_from_user := true }
        { t with sourceRoute := some (route r), routeFromUser := true } :=
      { rel with sourceRoute := rfl, routeFromUser := rfl }
    have k : Keeps t { t with sourceRoute := some (route r), routeFromUser := true } := by
      constructor <;> rfl
    obtain ⟨s', hp, -, m⟩ := push_fx_mid W
      (mid_tcb mid r' k (SendShape.keep k rfl)) (.Notice .Ok) (by simp) (by intro p h; cases h)
    refine ⟨s', ?_, ?_⟩
    · simp only [rules.TcpConnection.command_core, rules.TcpConnection.set_source_route, closed, listen,
        bind_ok, Bool.or_eq_true, decide_eq_true_eq, allowed, ↓reduceIte,
        rules.TcpConnection.tell, hp, TcpSpec.stepCore]
    · simpa only [TcpSpec.stepCore, Bool.or_eq_true, decide_eq_true_eq, allowed,
        ↓reduceIte, TcpSpec.releasedBy, List.nil_append, effect, notice] using m
  · obtain ⟨s', hp, -, m⟩ := push_fx_mid W mid (.Notice (.Error .Invalid)) (by simp) (by intro p h; cases h)
    refine ⟨s', ?_, ?_⟩
    · simp only [rules.TcpConnection.command_core, rules.TcpConnection.set_source_route, closed, listen,
        bind_ok, Bool.or_eq_true, decide_eq_true_eq, allowed, ↓reduceIte,
        rules.TcpConnection.fail, rules.TcpConnection.tell, hp, TcpSpec.stepCore]
    · simpa only [TcpSpec.stepCore, Bool.or_eq_true, decide_eq_true_eq, allowed,
        ↓reduceIte, TcpSpec.releasedBy, List.nil_append, effect, notice, error] using m

#print axioms set_nagle_core
#print axioms set_user_timeout_core
#print axioms set_keep_alive_core
#print axioms set_reports_core
#print axioms set_diffserv_core
#print axioms set_ttl_core
#print axioms set_source_route_core

end TcpEngineRefines

