import RfcFormTcpTimerFront
import TcpLayer.Top.Calls.AnswerWindow
import TcpLayer.Top.Calls.OpenNow
import TcpLayer.Top.Calls.Relation
import TcpLayer.Top.Calls.SentEntry
import TcpLayer.Top.Join.RecordPair

/-! # The octets that the log of an answered dial was given

While only the answer to its SYN came, the connection of an active OPEN has the first log of its record: a log that starts
over after it has no segment, and one that a segment reopened starts with that segment (`Answers.first_log`). So the octets
that the application gave SEND in the log are those of every SEND on the record (`Answers.given`). -/

open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.HostCalls.Uniq
open TcpLayerTopInv TcpLayerTopJoin
open Aeneas.Std (U8 U32)
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpTop

variable {iss : UInt32} {window : Nat}

/-- The SENDs in the entries of some events, none of them rebuilt from a cookie. -/
private theorem sendStream_events {Message : Type} : ∀ (record : List (Tagged Message)),
    (∀ t call, .rebuilt (.user t call) ∉ record.map Tagged.ev) →
    sendStream (entries (record.map Tagged.ev)) = (sendsOf record).flatten
  | [], _ => rfl
  | x :: rest, whole => by
    have ih := sendStream_events rest fun t call here => whole t call (List.mem_cons_of_mem _ here)
    obtain ⟨_, _, ev⟩ := x
    unfold sendStream sendsOf at ih ⊢
    cases ev with
    | entry e =>
      cases e with
      | user t call => cases call <;> simpa [entries] using ih
      | _ => exact ih
    | dropped | reset => exact ih
    | rebuilt e =>
      cases e with
      | user t call => exact (whole t call List.mem_cons_self).elim
      | _ => exact ih

/-- The answer is on the log, and it does not start the log. -/
private theorem Answers.inside {a : Agreed} {p : List Event} (answers : Answers a p iss window) :
    (∃ x, .received x ∈ p) ∧ ∀ y later, p ≠ .received y :: later := by
  obtain ⟨before, x, later, rfl, unheard, -, selected, -⟩ := answers
  refine ⟨⟨x, by simp⟩, fun y more is => ?_⟩
  cases before with
  | nil => cases selected
  | cons e rest =>
    obtain ⟨rfl, -⟩ := List.cons.inj is
    simp [rxs, Event.rx?] at unheard

section Record

variable {Message Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat}
  {log : List (HostEv Message)} {cs : Nat → List (Inc Message)} {cookies : Option Cookie.Tag} {nm : Nat}

/-- **An answered log of an active OPEN is the first of its record.** -/
private theorem Answers.first_log (reads : HostReads cfgOf secret tolPpm tcpEndpointConfig log cs cookies)
    (openFirst : OpenFirst (subLog nm log)) (clean : AllListenStartClean (cs nm))
    {pair : Option (Lookup.Pair Address)} {t : Nat} {here : Address} {port : UInt16} {remote : Lookup.Socket Address}
    {b : Bool} {route : Option (List Nat)}
    (opened : ⟨pair, some (.active port remote), .entry (.user t (.openActive (some here) b route))⟩ ∈ subLog nm log)
    {k : Nat} {c : Inc Message} (place : (cs nm)[k]? = some c) (answers : Answers c.agreed c.proto iss window) : k = 0 := by
  obtain ⟨⟨x, came⟩, starts⟩ := answers.inside
  have record := reads.1 nm (mem_names_of_conn_mem (mem_subLog opened))
  cases k with
  | zero => rfl
  | succ k =>
    have before := List.getElem?_eq_getElem (Nat.lt_of_succ_lt (List.getElem?_eq_some_iff.mp place).1)
    obtain ⟨_, ⟨-, -, carried⟩, -⟩ := follows_at none _ k _ c record.2.1 before place
    cases start : c.start with
    | fresh => exact ((quiet_of_restart reads openFirst clean opened place (.inl start)).1 _ came (.inr ⟨x, rfl⟩)).elim
    | listen => exact ((quiet_of_restart reads openFirst clean opened place (.inr start)).1 _ came (.inr ⟨x, rfl⟩)).elim
    | resumed => simp only [start] at carried
    | reopened =>
      simp only [start] at carried
      obtain ⟨_, y, m, -, -, carried⟩ := carried
      refine (starts y (proj (entries c.own)) ?_).elim
      rw [Conn.proto, Conn.log, carried, Uniq.entries_append, SendStream.proj_append, reopenCarried_proj]
      rfl

end Record

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : memory.Config} {key : Aeneas.Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey}
  {deviceMtu : U32} {s : Tcp M Bf Rn Rw Ow} {l : List TcpSettleEv} {h : List LayerEvSettle}

/-- **What an answered connection of an active OPEN was given** is every SEND on its record. -/
theorem Answers.given (rel : TcpRel mem laws config key cookieKey deviceMtu s l h) {nm t : Nat}
    {pair : Option (Lookup.Pair Address)} {here : Address} {port : UInt16} {remote : Lookup.Socket Address}
    {b : Bool} {route : Option (List Nat)}
    (opened : .conn nm ⟨pair, some (.active port remote), .entry (.user t (.openActive (some here) b route))⟩ ∈
      toHostLog (project l))
    {cs : Nat → List (Inc Msg)}
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog (project l)) cs (tcpCookieTags cookieKey))
    {c : Inc Msg} {log : List (Ev Msg)}
    (now : current (cs nm) (subLog nm (toHostLog (project l))).length = some (c, log)) (answers : Answers c.agreed c.proto iss window) :
    sendStream (entries c.log) = (sendsOf (subLog nm (toHostLog (project l)))).flatten := by
  have named := mem_names_of_conn_mem opened
  have record := reads.1 nm named
  obtain ⟨last, -⟩ := last_now reads named now
  obtain ⟨-, _, base, -⟩ := rel
  obtain ⟨own, reads₀, rows, -⟩ := base.witness
  have clean := listenClean_every_reading (reads₀.1 nm named) record (rows.rows.reopen_no_syn_data nm named)
    (rows.rows.listen_start_clean nm named)
  rw [List.getLast?_eq_getElem?] at last
  have place := answers.first_log reads (base.opened.first nm) clean (TcpLayerCookie.mem_subLog_of_conn_mem' opened) last
  rw [place] at last
  obtain ⟨_, carried⟩ := first_of_recReads record last
  obtain ⟨z, rest, is, -⟩ := record.1
  obtain rfl : c = z := by simpa [is] using last.symm
  obtain rfl : rest = [] := List.eq_nil_of_length_eq_zero (by simpa [is] using place)
  have events := record.ownEvents
  rw [is, List.map_singleton, List.flatten_singleton] at events
  have logged : c.log = (subLog nm (toHostLog (project l))).map Tagged.ev := by
    rw [events, show c.log = c.carried ++ c.own from rfl, carried, List.nil_append]
  rw [logged]
  exact sendStream_events _ fun t call => logged ▸ rebuilt_call_not_mem record last

#print axioms Answers.given

end TcpTop
