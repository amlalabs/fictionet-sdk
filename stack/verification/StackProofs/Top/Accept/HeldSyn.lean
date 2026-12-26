import StackProofs.Top.Accept.DialNow
import StackProofs.Top.Accept.FinalStands
import StackProofs.Top.Accept.SentInFrame
import TcpLayer.Top.Calls.SynHeldBack

/-! # Over IPv4, only a local network error loses the SYN of a dial

`held_syn4`. TCP puts a SYN off that IP refused for want of a route or of the source address (`TcpRel.lost_syn`). A SYN
has 40 octets at most, and no path over IPv4 refuses that for its size (`LostPlaced.large`). A reset is no SYN. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopJoin (project)

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {s : Settings} {n : Nat} {state : p.State} {m : PublicModel p} {g : Program} {r : Records}
  {d : Dial}

theorem held_syn4 (stood : Stood codeOffsets s n state m g r) (dialled : d ∈ g.dials) {a : Std.Array U8 4#usize}
    (four : d.remote.address = .V4 a) {tx : Tx} (syn : tx.seg.isSyn = true)
    (held : ConnectionNow codeOffsets s r d.nm fun _ log =>
      ended (proj (entries log)) = false ∧ tx ∈ txs (proj (entries log)) ∧
        Withheld (tcpNameId d.nm) d.toFlow.pair tx r.tcpLog) :
    ∃ more, .unsentSeg (tcpNameId d.nm) d.toFlow.pair tx more (.refused .localNetwork) true ∈ project r.tcpLog := by
  obtain ⟨_, _, _, named, reads, now, -, live, sent, e, there, back⟩ := held
  obtain ⟨named, reads, now⟩ := reads_at_model stood.with_.holds stood.with_.records named reads now
  obtain ⟨last, rfl⟩ := TcpTop.last_now reads named now
  obtain ⟨_, _, _, _, opened⟩ := stood.with_.syns.opened dialled
  rw [stood.with_.records.tcpLog] at opened
  have rel := stood.with_.reached.tcp.1
  have logged : e ∈ project m.tcpLog := stood.with_.records.tcpLog ▸ there
  have v4 : ∃ a, d.toFlow.pair.remoteSocket.address = .v4 a := ⟨_, congrArg tcpToAddr four⟩
  have large := stood.lost.large e there d.toFlow.pair tx
  obtain ⟨lost, limited⟩ := TcpTop.TcpRel.lost_syn rel (nm := tcpNameId d.nm) (pair := d.toFlow.pair) syn
  have goes_on {pair : Option (Lookup.Pair HostForm.Address)} {t : Nat}
      (ends : .conn (tcpNameId d.nm) ⟨pair, none, .entry (.wire (.closed t .abort))⟩ ∈ toHostLog [e]) : False :=
    absurd (TcpTop.dial_ended rel opened reads last sent (TcpTop.toHostLog_mem logged ends) rfl) (Bool.eq_false_iff.mp live)
  cases e with
  | connRstOwe =>
    obtain ⟨rfl, rfl, rfl⟩ := back
    exact (TcpTop.no_owed_reset rel reads named (List.mem_of_getLast? last) sent syn logged).elim
  | abortOwe | keepAliveAbortOwe => obtain ⟨rfl, rfl, -⟩ := back; exact (goes_on (.tail _ (.tail _ (.head _)))).elim
  | unsentSeg _ _ _ more why =>
    obtain ⟨rfl, rfl, rfl, rfl⟩ := back
    obtain ⟨route, source, short⟩ := lost _ _ logged
    have reached := stood.lost.reached _ _ _ _ _ _ there
    cases why with
    | addressUnreachableReport => exact (reached rfl).elim
    | tooLarge => have := large (.inl ⟨_, _, _, _, rfl⟩) v4; omega
    | refused why =>
      cases why with
      | localNetwork => exact ⟨more, there⟩
      | noRoute => exact (route rfl).elim
      | arguments => exact (source rfl).elim
      | addressUnreachable6 => exact (reached rfl).elim
      | tooLarge => have := large (.inr (.inl ⟨_, _, _, rfl⟩)) v4; omega
  | pathLimited =>
    obtain ⟨rfl, rfl, rfl, rfl⟩ := back
    have := limited _ _ _ logged
    have := large (.inr (.inr ⟨_, _, _, _, _, rfl⟩)) v4
    omega
  | _ => exact back.elim

#print axioms held_syn4

end StackAccept
