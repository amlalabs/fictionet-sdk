import TcpEngineRefines.CommandWrap
import TcpEngineRefines.Events.Settings
import TcpEngineRefines.Events.Thresholds
import TcpEngineRefines.Events.Status

/-! # The settings and the status commands as public step theorems

Eleven commands whose spec event draws no ISS, which quiet time never
blocks, and whose core stages no segment and releases none: the nine
settings (RFC 9293 sections 3.7.4, 3.8.3, 3.8.4, 3.9.1 and 3.9.2) and the
two status queries (RFC 9293 section 3.10.6). Each core is proved against
`TcpSpec.stepCore` (Events/Settings.lean, Events/Thresholds.lean,
Events/Status.lean); `command_event_still` puts it through
`command_event_plain`.
-/

open Aeneas Aeneas.Std Result
open fictionet_engine_tcp fictionet_core

namespace TcpEngineRefines

variable {B S : Type} {SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER : Usize}

/-- A command whose event `e` takes no ISS and is never blocked by quiet
time, whose spec core releases nothing and emits no segment, and whose
translated core is `stepCore` from the start of the event, has its public
step theorem. -/
theorem command_event_still (W : World B S) (x : types.Command B) (e : TcpSpec.Event)
    (hev : ∀ iss, (command W.view x).event iss = e)
    (fresh : ∀ src now, e.freshIss src now) (cycle : e.IssInCycle)
    (unblocked : ∀ t, TcpSpec.quietBlocked t e = false)
    (spec : ∀ t c, TcpSpec.releasedBy t c e = [] ∧ TcpSpec.Plain (TcpSpec.stepCore t c e).2.1)
    (core : ∀ (s : TcpConnection B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER) a t c,
      Mid W s a t [] [] →
      ∃ s', rules.TcpConnection.command_core W.asRef W.asMut W.clone W.services s x =
          ok ((TcpSpec.stepCore t c e).2.2, s') ∧
        Mid W s' a (TcpSpec.stepCore t c e).1 (TcpSpec.releasedBy t c e)
          (TcpSpec.stepCore t c e).2.1) :
    CommandEventAt W SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER x := by
  have guarded : ∀ t c, TcpSpec.guardedCore t c e = TcpSpec.stepCore t c e := by
    intro t c; simp [TcpSpec.guardedCore, unblocked t]
  have release : ∀ t c, TcpSpec.guardedRelease t c e = TcpSpec.releasedBy t c e := by
    intro t c; simp [TcpSpec.guardedRelease, unblocked t]
  refine command_event_plain W x ?_ ?_
  · intro t c iss
    rw [hev, guarded, release]
    exact spec t c
  · intro s a t mid _ _ _
    refine ⟨0, by rw [hev]; exact fresh _ _, by rw [hev]; exact cycle, ?_⟩
    obtain ⟨s', h, m⟩ := core s a t a.choice mid
    refine ⟨s', (TcpSpec.stepCore t a.choice e).2.1, ?_, ?_, ?_⟩
    · rw [hev, guarded]; exact h
    · rw [hev, guarded, release, (spec t a.choice).1, List.nil_append]
    · rw [hev, guarded, release]; exact m

/-- The spec facts of `command_event_still` for an event whose core
answers the user and touches no segment, closed by computation. -/
macro "still_spec" : tactic =>
  `(tactic| (
    intro t c
    refine ⟨rfl, ?_⟩
    intro e he p hp
    subst hp
    simp only [TcpSpec.stepCore] at he
    all_goals (repeat' split at he)
    all_goals simp_all))

/-- RFC 9293 section 3.7.4: Nagle's algorithm on or off. -/
theorem set_nagle_event (W : World B S) (on : Bool) :
    CommandEventAt W SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER (.SetNagle on) :=
  command_event_still W _ (.setNagle on) (fun _ => rfl) (fun _ _ => trivial) trivial
    (fun _ => rfl) (by still_spec) (fun _ _ _ c mid => set_nagle_core W c mid on)

/-- RFC 9293 section 3.8.3: the R1 and R2 thresholds. -/
theorem set_thresholds_event (W : World B S) (r1 : U64) (r2 : Option U64) :
    CommandEventAt W SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER (.SetThresholds r1 r2) :=
  command_event_still W _ (.setThresholds r1.val (r2.map (·.val))) (fun _ => rfl)
    (fun _ _ => trivial) trivial (fun _ => rfl) (by still_spec)
    (fun _ _ _ c mid => set_thresholds_core W c mid r1 r2)

/-- RFC 9293 section 3.8.3 (MUST-23): R2 for a SYN. -/
theorem set_syn_timeout_event (W : World B S) (d : U64) :
    CommandEventAt W SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER (.SetSynTimeout d) :=
  command_event_still W _ (.setSynTimeout d.val) (fun _ => rfl) (fun _ _ => trivial) trivial
    (fun _ => rfl) (by still_spec) (fun _ _ _ c mid => set_syn_timeout_core W c mid d)

/-- RFC 9293 section 3.8.3: the user timeout. -/
theorem set_user_timeout_event (W : World B S) (d : U64) :
    CommandEventAt W SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER (.SetUserTimeout d) :=
  command_event_still W _ (.setUserTimeout d.val) (fun _ => rfl) (fun _ _ => trivial) trivial
    (fun _ => rfl) (by still_spec) (fun _ _ _ c mid => set_user_timeout_core W c mid d)

/-- RFC 9293 section 3.8.4: keep-alive on or off, with its parameters. -/
theorem set_keep_alive_event (W : World B S) (on : Bool) (idle interval limit : U64) :
    CommandEventAt W SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER
      (.SetKeepAlive on idle interval limit) :=
  command_event_still W _ (.setKeepAlive on idle.val interval.val limit.val) (fun _ => rfl)
    (fun _ _ => trivial) trivial (fun _ => rfl) (by still_spec)
    (fun _ _ _ c mid => set_keep_alive_core W c mid on idle interval limit)

/-- RFC 9293 sections 3.9.1 and 3.10.6: error and delivery reports. -/
theorem set_reports_event (W : World B S) (on : Bool) :
    CommandEventAt W SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER (.SetReports on) :=
  command_event_still W _ (.setReports on) (fun _ => rfl) (fun _ _ => trivial) trivial
    (fun _ => rfl) (by still_spec) (fun _ _ _ c mid => set_reports_core W c mid on)

/-- RFC 9293 section 3.9.1: the DiffServ field. -/
theorem set_diffserv_event (W : World B S) (v : U8) :
    CommandEventAt W SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER (.SetDiffserv v) :=
  command_event_still W _ (.setDiffserv (byte v)) (fun _ => rfl) (fun _ _ => trivial) trivial
    (fun _ => rfl) (by still_spec) (fun _ _ _ c mid => set_diffserv_core W c mid v)

/-- RFC 9293 section 3.9.1: the TTL. -/
theorem set_ttl_event (W : World B S) (v : U8) :
    CommandEventAt W SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER (.SetTtl v) :=
  command_event_still W _ (.setTtl (byte v)) (fun _ => rfl) (fun _ _ => trivial) trivial
    (fun _ => rfl) (by still_spec) (fun _ _ _ c mid => set_ttl_core W c mid v)

/-- RFC 9293 sections 3.9.1 and 3.9.2: the source route. -/
theorem set_source_route_event (W : World B S) (r : types.Route) :
    CommandEventAt W SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER (.SetSourceRoute r) :=
  command_event_still W _ (.setSourceRoute (route r)) (fun _ => rfl) (fun _ _ => trivial) trivial
    (fun _ => rfl) (by still_spec) (fun _ _ _ c mid => set_source_route_core W c mid r)

/-- RFC 9293 section 3.10.6: STATUS. -/
theorem status_event (W : World B S) :
    CommandEventAt W SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER .Status :=
  command_event_still W _ .status (fun _ => rfl) (fun _ _ => trivial) trivial
    (fun _ => rfl) (by still_spec) (fun _ _ _ c mid => status_core W c mid)

/-- RFC 9293 sections 3.8.5 and 3.10.6: the urgent pointer's status. -/
theorem urgent_status_event (W : World B S) :
    CommandEventAt W SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER .UrgentStatus :=
  command_event_still W _ .urgentStatus (fun _ => rfl) (fun _ _ => trivial) trivial
    (fun _ => rfl) (by still_spec) (fun _ _ _ c mid => urgent_status_core W c mid)

#print axioms command_event_still
#print axioms set_nagle_event
#print axioms set_thresholds_event
#print axioms set_syn_timeout_event
#print axioms set_user_timeout_event
#print axioms set_keep_alive_event
#print axioms set_reports_event
#print axioms set_diffserv_event
#print axioms set_ttl_event
#print axioms set_source_route_event
#print axioms status_event
#print axioms urgent_status_event

end TcpEngineRefines
