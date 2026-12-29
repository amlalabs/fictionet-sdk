module

public import FictionetLayerTcp.Groups.assemble_Runs

@[expose] public section

/-! # A row with the timers of another

The planner of a resend answers it as it answers the row itself (`data_mss_timers`, `plan_resend_timers`,
`plan_path_retry_timers`). -/

open Aeneas Aeneas.Std fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type}

/-- `row` with the timers, the probes, the keep-alives, the marks and the reports of `other`. -/
abbrev withTimersOf (row other : conn.Conn B E) : conn.Conn B E :=
  { row with
    owes := other.owes
    changed := other.changed
    reset := other.reset
    reports := other.reports
    incarnation.ack_owed := other.incarnation.ack_owed
    incarnation.idle := other.incarnation.idle
    incarnation.keep_alive_owed := other.incarnation.keep_alive_owed
    incarnation.cold_mask := other.incarnation.cold_mask
    incarnation.timers := other.incarnation.timers
    incarnation.probes_unanswered := other.incarnation.probes_unanswered
    incarnation.probe_answered := other.incarnation.probe_answered
    incarnation.idle_timeout_from := other.incarnation.idle_timeout_from
    incarnation.keep_alive_from := other.incarnation.keep_alive_from
    incarnation.last_keep_alive := other.incarnation.last_keep_alive
    incarnation.keep_alive_at := other.incarnation.keep_alive_at
    incarnation.user_timeout_at := other.incarnation.user_timeout_at
    incarnation.retrans := other.incarnation.retrans }

end TcpEffect
