import RfcFormTcpTimerFront
import TcpLayer.Top.Calls.OpenNow
import TcpLayer.Top.Calls.SegmentRan
import TcpLayer.Top.Calls.SentEntry

/-! # The log of a dial that heard at most one segment

The connection of an active OPEN that heard no second segment has one log, and it holds the whole record (`dial_log`). So the
octets that the application gave SEND in it are those of every SEND on the record (`dial_given`). -/

open Aeneas.Std (U8 U32)
open fictionet_layer_tcp
open Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.HostCalls.Uniq
open TcpLayerTopInv TcpLayerTopJoin
open fictionet_interface_streams.tcp (TcpName)

set_option autoImplicit false

namespace TcpTop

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

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : memory.Config} {key : Aeneas.Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey}
  {deviceMtu : U32} {s : Tcp M Bf Rn Rw Ow} {l : List TcpSettleEv} {h : List LayerEvSettle} {nm : TcpName} {t : Nat}
  {pair : Option (Lookup.Pair Address)} {here : Address} {port : UInt16} {remote : Lookup.Socket Address}
  {b : Bool} {route : Option (List Nat)} {cs : Nat → List (Inc Msg)} {c : Inc Msg} {log : List (Ev Msg)}

/-- **The log now of a dial that heard at most one segment** is its whole record. -/
theorem dial_log (rel : TcpRel mem laws config key cookieKey deviceMtu s l h)
    (opened : .conn (tcpNameId nm) ⟨pair, some (.active port remote),
      .entry (.user t (.openActive (some here) b route))⟩ ∈ toHostLog (project l))
    (heard : (subLog (tcpNameId nm) (toHostLog (project l))).countP (Heard ·.ev) ≤ 1)
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog (project l)) cs (tcpCookieTags cookieKey))
    (now : current (cs (tcpNameId nm)) (subLog (tcpNameId nm) (toHostLog (project l))).length = some (c, log))
    (begun : phase c.agreed c.proto ≠ .start ∨ activeOpen c.log = true) :
    c.log = (subLog (tcpNameId nm) (toHostLog (project l))).map Tagged.ev := by
  have named := mem_names_of_conn_mem opened
  obtain ⟨_, _, own, rows, -⟩ := dial_last rel opened
  have clean := listenClean_every_reading (own.1 _ named) (reads.1 _ named) (rows.reopen_no_syn_data _ named)
    (rows.listen_start_clean _ named)
  exact sole_log reads (let ⟨_, _, base, _⟩ := rel; base.opened.first _) clean
    (TcpLayerCookie.mem_subLog_of_conn_mem' opened) (last_now reads named now).1
    (fun quiet => quiet_log quiet.1 quiet.2 begun) (.of_one ((heard_ran (dial_shaped rel opened)).trans heard))

/-- **What it was given** is every SEND on its record. -/
theorem dial_given (rel : TcpRel mem laws config key cookieKey deviceMtu s l h)
    (opened : .conn (tcpNameId nm) ⟨pair, some (.active port remote),
      .entry (.user t (.openActive (some here) b route))⟩ ∈ toHostLog (project l))
    (heard : (subLog (tcpNameId nm) (toHostLog (project l))).countP (Heard ·.ev) ≤ 1)
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog (project l)) cs (tcpCookieTags cookieKey))
    (now : current (cs (tcpNameId nm)) (subLog (tcpNameId nm) (toHostLog (project l))).length = some (c, log))
    (begun : phase c.agreed c.proto ≠ .start ∨ activeOpen c.log = true) :
    sendStream (entries c.log) = (sendsOf (subLog (tcpNameId nm) (toHostLog (project l)))).flatten := by
  rw [dial_log rel opened heard reads now begun]
  refine sendStream_events _ fun t call there => ?_
  obtain ⟨x, inside, is⟩ := List.mem_map.mp there
  exact (dial_shaped rel opened x inside).1 _ is

#print axioms dial_given

end TcpTop
