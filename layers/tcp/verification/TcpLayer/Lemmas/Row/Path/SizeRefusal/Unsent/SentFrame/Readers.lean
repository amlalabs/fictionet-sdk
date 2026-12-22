import TcpLayer.Lemmas.Row.Path.SizeRefusal.Unsent.SentFrame.Sim
import FictionetLayerTcp.Groups.alive_Conn_keep_alive_eligible
import FictionetLayerTcp.Groups.arrive_Conn_returns_to_listen
import FictionetLayerTcp.Groups.alive_Conn_half_open_user_timeout_deadline
import FictionetLayerTcp.Groups.arrive_Conn_first_syn_ack_owed
import FictionetLayerTcp.Groups.assemble_Run
import FictionetLayerTcp.Groups.conn_Conn_rto_ms
import FictionetLayerTcp.Groups.conn_Conn_unsent
import FictionetLayerTcp.Groups.output_Conn_fin_unsent
import FictionetLayerTcp.Groups.output_Conn_resend_waits
import FictionetLayerTcp.Groups.output_SWS_OVERRIDE_MS
import FictionetLayerTcp.Groups.alive_Conn_user_timeout_deadline
import FictionetLayerTcp.Groups.output_Conn_sent

/-! # Callees of `Conn::sent` that read a row and never its path MSS preserves the path MSS and IPv6 wait marker -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerSentFrame

theorem rto_ms_path {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (fields : SendFields) (c : conn.Conn B E) :
    conn.Conn.rto_ms iR iM eR eM (SendFields.row fields c) = conn.Conn.rto_ms iR iM eR eM c := rfl

theorem rto_ms_read {B E : Type} {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {fields : SendFields} {x y : conn.Conn B E} (h : x = SendFields.row fields y) :
    conn.Conn.rto_ms iR iM eR eM x = conn.Conn.rto_ms iR iM eR eM y := by
  subst h
  exact rto_ms_path iR iM eR eM fields y

macro_rules
  | `(tactic| send_read $fields) => `(tactic| with_reducible_and_instances refine bind_eq (rto_ms_read (fields := $fields) rfl) (fun _ => ?_))
  | `(tactic| path_read) => `(tactic| with_reducible_and_instances refine bind_eq (rto_ms_read (fields := { pathMss := some _ }) rfl) (fun _ => ?_))

theorem unsent_path {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (fields : SendFields) (c : conn.Conn B E) :
    conn.Conn.unsent iR iM eR eM (SendFields.row fields c) = conn.Conn.unsent iR iM eR eM c := rfl

theorem unsent_read {B E : Type} {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {fields : SendFields} {x y : conn.Conn B E} (h : x = SendFields.row fields y) :
    conn.Conn.unsent iR iM eR eM x = conn.Conn.unsent iR iM eR eM y := by
  subst h
  exact unsent_path iR iM eR eM fields y

macro_rules
  | `(tactic| send_read $fields) => `(tactic| with_reducible_and_instances refine bind_eq (unsent_read (fields := $fields) rfl) (fun _ => ?_))
  | `(tactic| path_read) => `(tactic| with_reducible_and_instances refine bind_eq (unsent_read (fields := { pathMss := some _ }) rfl) (fun _ => ?_))

theorem persist_ms_path {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (fields : SendFields) (c : conn.Conn B E) :
    output.Conn.persist_ms iR iM eR eM (SendFields.row fields c) = output.Conn.persist_ms iR iM eR eM c := rfl

theorem persist_ms_read {B E : Type} {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {fields : SendFields} {x y : conn.Conn B E} (h : x = SendFields.row fields y) :
    output.Conn.persist_ms iR iM eR eM x = output.Conn.persist_ms iR iM eR eM y := by
  subst h
  exact persist_ms_path iR iM eR eM fields y

macro_rules
  | `(tactic| send_read $fields) => `(tactic| with_reducible_and_instances refine bind_eq (persist_ms_read (fields := $fields) rfl) (fun _ => ?_))
  | `(tactic| path_read) => `(tactic| with_reducible_and_instances refine bind_eq (persist_ms_read (fields := { pathMss := some _ }) rfl) (fun _ => ?_))

theorem idle_on_path {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (fields : SendFields) (c : conn.Conn B E) :
    alive.Conn.idle_on iR iM eR eM (SendFields.row fields c) = alive.Conn.idle_on iR iM eR eM c := rfl

theorem idle_on_read {B E : Type} {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {fields : SendFields} {x y : conn.Conn B E} (h : x = SendFields.row fields y) :
    alive.Conn.idle_on iR iM eR eM x = alive.Conn.idle_on iR iM eR eM y := by
  subst h
  exact idle_on_path iR iM eR eM fields y

macro_rules
  | `(tactic| send_read $fields) => `(tactic| with_reducible_and_instances refine bind_eq (idle_on_read (fields := $fields) rfl) (fun _ => ?_))
  | `(tactic| path_read) => `(tactic| with_reducible_and_instances refine bind_eq (idle_on_read (fields := { pathMss := some _ }) rfl) (fun _ => ?_))

theorem resend_waits_path {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (fields : SendFields) (c : conn.Conn B E) (plan : output.Plan) :
    output.Conn.resend_waits iR iM eR eM (SendFields.row fields c) plan = output.Conn.resend_waits iR iM eR eM c plan := rfl

theorem resend_waits_read {B E : Type} {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {fields : SendFields} {x y : conn.Conn B E} {plan : output.Plan} (h : x = SendFields.row fields y) :
    output.Conn.resend_waits iR iM eR eM x plan = output.Conn.resend_waits iR iM eR eM y plan := by
  subst h
  exact resend_waits_path iR iM eR eM fields y plan

macro_rules
  | `(tactic| send_read $fields) => `(tactic| with_reducible_and_instances refine bind_eq (resend_waits_read (fields := $fields) rfl) (fun _ => ?_))
  | `(tactic| path_read) => `(tactic| with_reducible_and_instances refine bind_eq (resend_waits_read (fields := { pathMss := some _ }) rfl) (fun _ => ?_))

theorem first_syn_ack_owed_path {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (fields : SendFields) (c : conn.Conn B E) :
    arrive.Conn.first_syn_ack_owed iR iM eR eM (SendFields.row fields c) = arrive.Conn.first_syn_ack_owed iR iM eR eM c := rfl

theorem first_syn_ack_owed_read {B E : Type} {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {fields : SendFields} {x y : conn.Conn B E} (h : x = SendFields.row fields y) :
    arrive.Conn.first_syn_ack_owed iR iM eR eM x = arrive.Conn.first_syn_ack_owed iR iM eR eM y := by
  subst h
  exact first_syn_ack_owed_path iR iM eR eM fields y

macro_rules
  | `(tactic| send_read $fields) => `(tactic| with_reducible_and_instances refine bind_eq (first_syn_ack_owed_read (fields := $fields) rfl) (fun _ => ?_))
  | `(tactic| path_read) => `(tactic| with_reducible_and_instances refine bind_eq (first_syn_ack_owed_read (fields := { pathMss := some _ }) rfl) (fun _ => ?_))

theorem fin_unsent_path {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (fields : SendFields) (c : conn.Conn B E) :
    output.Conn.fin_unsent iR iM eR eM (SendFields.row fields c) = output.Conn.fin_unsent iR iM eR eM c := rfl

theorem fin_unsent_read {B E : Type} {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {fields : SendFields} {x y : conn.Conn B E} (h : x = SendFields.row fields y) :
    output.Conn.fin_unsent iR iM eR eM x = output.Conn.fin_unsent iR iM eR eM y := by
  subst h
  exact fin_unsent_path iR iM eR eM fields y

macro_rules
  | `(tactic| send_read $fields) => `(tactic| with_reducible_and_instances refine bind_eq (fin_unsent_read (fields := $fields) rfl) (fun _ => ?_))
  | `(tactic| path_read) => `(tactic| with_reducible_and_instances refine bind_eq (fin_unsent_read (fields := { pathMss := some _ }) rfl) (fun _ => ?_))

theorem keep_alive_eligible_path {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (fields : SendFields) (c : conn.Conn B E) :
    alive.Conn.keep_alive_eligible iR iM eR eM (SendFields.row fields c) = alive.Conn.keep_alive_eligible iR iM eR eM c := rfl

theorem keep_alive_eligible_read {B E : Type} {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {fields : SendFields} {x y : conn.Conn B E} (h : x = SendFields.row fields y) :
    alive.Conn.keep_alive_eligible iR iM eR eM x = alive.Conn.keep_alive_eligible iR iM eR eM y := by
  subst h
  exact keep_alive_eligible_path iR iM eR eM fields y

macro_rules
  | `(tactic| send_read $fields) => `(tactic| with_reducible_and_instances refine bind_eq (keep_alive_eligible_read (fields := $fields) rfl) (fun _ => ?_))
  | `(tactic| path_read) => `(tactic| with_reducible_and_instances refine bind_eq (keep_alive_eligible_read (fields := { pathMss := some _ }) rfl) (fun _ => ?_))

theorem user_timeout_deadline_path {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (fields : SendFields) (c : conn.Conn B E) :
    alive.Conn.user_timeout_deadline iR iM eR eM (SendFields.row fields c) = alive.Conn.user_timeout_deadline iR iM eR eM c := rfl

theorem user_timeout_deadline_read {B E : Type} {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {fields : SendFields} {x y : conn.Conn B E} (h : x = SendFields.row fields y) :
    alive.Conn.user_timeout_deadline iR iM eR eM x = alive.Conn.user_timeout_deadline iR iM eR eM y := by
  subst h
  exact user_timeout_deadline_path iR iM eR eM fields y

macro_rules
  | `(tactic| send_read $fields) => `(tactic| with_reducible_and_instances refine bind_eq (user_timeout_deadline_read (fields := $fields) rfl) (fun _ => ?_))
  | `(tactic| path_read) => `(tactic| with_reducible_and_instances refine bind_eq (user_timeout_deadline_read (fields := { pathMss := some _ }) rfl) (fun _ => ?_))

end TcpLayerSentFrame
