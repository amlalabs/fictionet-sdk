import TcpLayer.Lemmas.Frame.Host.Due
import TcpLayer.Lemmas.Handshake.RowSpecs.SettingPreservesArmAfterSettle

/-! # `DueInv` at a row that a setting or a RELEASE changed -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopFrameHostDue

set_option autoImplicit false

namespace TcpLayerTopHandshakeRowSpecs

/-- A setting keeps the clauses of `DueInv` at its row; so does a RELEASE, which moves the end of TIME-WAIT. -/
theorem SettingPreserves.changedDue {deviceMtu : U32} {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {s s' : Tcp M Bf Rn Rw Ow} {cs cs' : Nat → List (Inc Msg)} {l l' : List (CallsEv Msg)}
    {at_ : Usize} {row after : conn.Conn Bf Rn} {inc inc' : Inc Msg} {now timeWait wake : U64} {orphaned twAtFar : Bool}
    (kept : SettingPreserves { row with now := now } after)
    (since : after.retrans.retry_since = row.retrans.retry_since) (due : DueInv deviceMtu mem laws s cs l)
    (was : ActiveRowInc deviceMtu mem laws s cs l at_ row inc) (clock : s.clock.val ≤ s'.clock.val)
    (calls : ∀ t nm, CallsEv.deferred t nm ∈ l → CallsEv.deferred t nm ∈ l')
    (agreed : inc'.agreed = inc.agreed) (proto : inc'.proto = inc.proto)
    (waits : WindowWaits after inc'.agreed (entries inc'.log)) (resends : ResendKept after inc' s'.clock) :
    ChangedDue deviceMtu mem laws s' cs' l' at_
      { after with
        orphaned := orphaned
        incarnation := { after.incarnation with
          tw_at_far := twAtFar
          timers := { after.incarnation.timers with time_wait := timeWait, wake := wake } } } inc' :=
  changedDue_of_frame due was.1 (fun _ => was) clock calls (fun _ => waits.of_frame id)
    (fun _ => resends.of_frame id) (by rw [agreed, proto])
    (by rw [agreed, proto]) (.of_same agreed proto) kept.owes_mono
    (fun put => .inr (by rw [show (after.cold_mask.val &&& conn.COLD_DEFERRED.val) = _ from kept.cold_deferred]; exact put))
    (congrArg (fun generation => tcpNameId { row := at_, generation := generation }) kept.generation)
    kept.state kept.send (congrArg (·.len) kept.send_buffer) (.inl (by rw [kept.agreed])) (by rw [kept.agreed])
    kept.ack_owed kept.reset (congrArg (·.rto) kept.rtt) kept.ecn_hold kept.timer_retx kept.timer_persist kept.timer_ack
    (congrArg (·.first_syn_ack) kept.send_cold) (congrArg (·.ts_bytes) kept.send_cold)
    (congrArg (·.ts_bytes_at) kept.send_cold) since kept.retrans_r2_syn kept.retrans_count

end TcpLayerTopHandshakeRowSpecs
