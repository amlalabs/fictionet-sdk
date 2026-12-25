import StackProofs.Top.Accept.TcpAtRest
import TcpLayer.Top.Calls.DialNow
import TcpLayer.Top.Calls.SentOnRecord
import TcpLayer.Top.Calls.SentPair

/-! # The connection of a dial, as TCP's record has it now

It is over, or it is between the ends of the dial and has begun (`Stood.dial_now`). What its log sent is on the record
(`Stood.dial_sent`), and goes between those ends (`Stood.sent_pair`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopJoin (project)

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {s : Settings} {n : Nat} {state : p.State} {m : PublicModel p} {g : Program}
  {r : Records} {d : Dial}

/-- The active OPEN of a dial is on the record of the model. -/
theorem Stood.dial_opened (stood : Stood codeOffsets s n state m g r) (dialled : d ∈ g.dials) :
    ∃ ends t b route, .conn (tcpNameId d.nm)
      ⟨ends, some (.active d.toFlow.pair.localSocket.port d.toFlow.pair.remoteSocket), .entry (.user t (.openActive (some d.toFlow.pair.localSocket.address) b route))⟩ ∈ toHostLog (project m.tcpLog) := by
  obtain ⟨past, later, split, quiet, -⟩ := stood.with_.syns d dialled
  obtain ⟨ends, t, b, route, opened⟩ := quiet.opened
  refine ⟨ends, t, b, route, ?_⟩
  rw [← stood.with_.records.tcpLog, split, TcpLayerTopJoin.project_append, toHostLog_append]
  exact List.mem_append_left _ opened

/-- **The connection of a dial now**: over, or between the ends of the dial and begun. -/
theorem Stood.dial_now (stood : Stood codeOffsets s n state m g r) (dialled : d ∈ g.dials) :
    ConnectionNow codeOffsets s r d.nm fun c log => ended (proj (entries log)) = true ∨
      (c.pair = d.toFlow.pair ∧ (phase c.agreed (proj (entries log)) ≠ .start ∨ activeOpen log = true)) := by
  obtain ⟨_, _, _, _, opened⟩ := stood.dial_opened dialled
  obtain ⟨i, place⟩ := List.mem_iff_getElem?.mp opened
  obtain ⟨cs, c, reads, now, took, stands⟩ :=
    TcpTop.dial_now stood.with_.reached.tcp.1 codeOffsets.option (fun _ _ => rfl) place
  have holds := stood.with_.holds
  refine ⟨cs, c, c.log, ?_, ?_, ?_,
    fun syn rest first => (took syn rest first).imp id fun shift given => .inl (shift given),
    stands.imp_right fun ⟨ends, begun, _⟩ => ⟨ends, begun⟩⟩
  · rw [stood.with_.records.tcpLog]
    exact mem_names_of_conn_mem opened
  · rw [tcpHost_code, codeOffsets_cookie, holds.tcp, holds.mtu, holds.tcpKey, holds.cookieKey, stood.with_.records.tcpLog]
    exact reads
  · rw [stood.with_.records.tcpLog]
    exact now

/-- What the log of a dial sent is on the record. -/
theorem Stood.dial_sent (stood : Stood codeOffsets s n state m g r) (dialled : d ∈ g.dials)
    {cs : Nat → List (Inc fictionet_interface_datagrams.IcmpMessage)} {c : Inc fictionet_interface_datagrams.IcmpMessage}
    {log : List (Ev fictionet_interface_datagrams.IcmpMessage)}
    (named : tcpNameId d.nm ∈ names (toHostLog (project r.tcpLog)))
    (reads : HostReads (tcpHost codeOffsets s) s.tcpKey 0 tcpEndpointConfig (toHostLog (project r.tcpLog)) cs
      (s.cookieKey.map codeOffsets.cookie))
    (now : current (cs (tcpNameId d.nm)) (recordOf r (tcpNameId d.nm)).length = some (c, log)) {tx : Tx}
    (sent : tx ∈ txs (proj (entries log))) : ∃ x ∈ recordOf r (tcpNameId d.nm), ∃ more, x.ev = .entry (.sent tx more) := by
  obtain ⟨_, _, _, _, opened⟩ := stood.dial_opened dialled
  obtain ⟨named, reads, now⟩ := reads_at_model stood.with_.holds stood.with_.records named reads now
  obtain ⟨member, rfl⟩ := TcpTop.open_now reads named now
  unfold recordOf
  rw [stood.with_.records.tcpLog]
  exact TcpTop.sent_on_record stood.with_.reached.tcp.1 opened reads member sent

/-- A segment on the record of a dial goes between its ends. -/
theorem Stood.sent_pair (stood : Stood codeOffsets s n state m g r) (dialled : d ∈ g.dials)
    {x : Tagged fictionet_interface_datagrams.IcmpMessage} (entry : .conn (tcpNameId d.nm) x ∈ toHostLog (project r.tcpLog))
    {tx : Tx} {more : SendMore} (sent : x.ev = .entry (.sent tx more)) : x.pair = some d.toFlow.pair := by
  obtain ⟨_, _, _, _, opened⟩ := stood.dial_opened dialled
  exact TcpTop.sent_pair stood.with_.reached.tcp.1 opened (stood.with_.records.tcpLog ▸ entry) sent

#print axioms Stood.dial_now
#print axioms Stood.dial_sent

end StackAccept
