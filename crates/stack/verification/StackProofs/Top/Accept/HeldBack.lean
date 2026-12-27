import StackProofs.Top.Accept.DialNow
import StackProofs.Top.Accept.FinalStands
import StackProofs.Top.Accept.SentInFrame
import TcpLayer.Top.Calls.DialDevice6
import TcpLayer.Top.Calls.LostSize
import TcpLayer.Top.Calls.SynHeldBack
import TcpLayer.Top.Calls.SynNoReset

/-! # Only a local network error loses a segment of a dial that fits

`held_back`. TCP puts a segment off that IP refused for want of a route or of the source address (`TcpRel.lost_for`). A SYN
has 40 octets at most (`TcpRel.lost_syn`), and no refusal names a limit under 48 over IPv4, or under 1240 over IPv6, which
runs on no device of less than 1280 (`LostPlaced.large`, `TcpRel.dial_device6`): `held_syn`. A segment of text over IPv4
fits the device and the limit that a refusal names, unless that is under 68 (`TcpRel.lost_size`): `text_fits`. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopJoin (project)

set_option autoImplicit false

namespace StackAccept

open StackAcceptJoin StackGlue.Poll

variable {p : PublicProfile} {s : Settings} {n : Nat} {state : p.State} {m : PublicModel p} {g : Program} {r : Records}
  {d : Dial} {tx : Tx}

/-- TCP has the segment `tx` of `d`, whose connection goes on, as sent, and held it back. -/
def HeldNow (s : Settings) (r : Records) (d : Dial) (tx : Tx) : Prop :=
  ConnectionNow codeOffsets s r d.nm fun _ log =>
    ended (proj (entries log)) = false ∧ tx ∈ txs (proj (entries log)) ∧ Withheld (tcpNameId d.nm) d.toFlow.pair tx r.tcpLog

theorem held_back (stood : Stood codeOffsets s n state m g r) (dialled : d ∈ g.dials)
    (plain : tx.seg.header.flags.rst = false)
    (fits : ∀ e ∈ project r.tcpLog, HeldBack (tcpNameId d.nm) d.toFlow.pair tx e → ¬ TooLarge d.toFlow.pair tx e)
    (held : HeldNow s r d tx) :
    ∃ more, .unsentSeg (tcpNameId d.nm) d.toFlow.pair tx more (.refused .localNetwork) true ∈ project r.tcpLog := by
  obtain ⟨_, _, _, named, reads, now, -, live, sent, e, there, back⟩ := held
  obtain ⟨named, reads, now⟩ := reads_at_model stood.with_.holds stood.with_.records named reads now
  obtain ⟨last, rfl⟩ := TcpTop.last_now reads named now
  obtain ⟨_, _, _, _, opened⟩ := stood.with_.syns.opened dialled
  rw [stood.with_.records.tcpLog] at opened
  have rel := stood.with_.reached.tcp.1
  have logged : e ∈ project m.tcpLog := stood.with_.records.tcpLog ▸ there
  have fits := fits e there back
  have goes_on {pair : Option (Lookup.Pair HostForm.Address)} {t : Nat}
      (ends : .conn (tcpNameId d.nm) ⟨pair, none, .entry (.wire (.closed t .abort))⟩ ∈ toHostLog [e]) : False :=
    absurd (TcpTop.dial_ended rel opened reads last sent (TcpTop.toHostLog_mem logged ends) rfl) (Bool.eq_false_iff.mp live)
  cases e with
  | connRstOwe => obtain ⟨rfl, rfl, rfl⟩ := back; exact (TcpTop.no_owed_reset rel plain logged).elim
  | abortOwe | keepAliveAbortOwe => obtain ⟨rfl, rfl, -⟩ := back; exact (goes_on (.tail _ (.tail _ (.head _)))).elim
  | unsentSeg _ _ _ more why =>
    obtain ⟨rfl, rfl, rfl, rfl⟩ := back
    have other := TcpTop.TcpRel.lost_for rel logged
    have reached := stood.lost.reached _ _ _ _ _ _ there
    cases why with
    | addressUnreachableReport => exact (reached rfl).elim
    | tooLarge => exact (fits (.inl ⟨_, _, _, _, rfl⟩)).elim
    | refused why =>
      cases why with
      | localNetwork => exact ⟨more, there⟩
      | noRoute => exact (other (by simp)).elim
      | arguments => exact (other (by simp)).elim
      | addressUnreachable6 => exact (reached rfl).elim
      | tooLarge => exact (fits (.inr (.inl ⟨_, _, _, rfl⟩))).elim
  | pathLimited => obtain ⟨rfl, rfl, rfl, rfl⟩ := back; exact (fits (.inr (.inr ⟨_, _, _, _, _, rfl⟩))).elim
  | _ => exact back.elim

theorem Stood.ip_mtu_least (stood : Stood codeOffsets s n state m g r) : 68 ≤ s.ip.mtu.val := by
  obtain ⟨_, _, _, _, _, _, at_⟩ := reached_ip stood.with_.reached
  rw [stood.with_.holds.ip, ← at_.mtu_eq_base]
  exact (nativeConfigOk_mtu4_ge_68 at_.inv.cfgOk).1

/-- No SYN over IPv6 is held back on a device that is too small for IPv6. -/
private theorem held_device6 (stood : Stood codeOffsets s n state m g r) (dialled : d ∈ g.dials) (syn : tx.seg.isSyn = true)
    (held : HeldNow s r d tx) {a : BitVec 128} (six : d.toFlow.pair.remoteSocket.address = .v6 a) : 1280 ≤ s.ip.mtu.val := by
  obtain ⟨_, _, _, named, reads, now, -, live, sent, -⟩ := held
  obtain ⟨named, reads, now⟩ := reads_at_model stood.with_.holds stood.with_.records named reads now
  obtain ⟨last, rfl⟩ := TcpTop.last_now reads named now
  obtain ⟨_, _, _, _, opened⟩ := stood.with_.records.tcpLog ▸ stood.with_.syns.opened dialled
  have least := stood.ip_mtu_least
  have mtu : s.ip.mtu.val = m.base.mtu.val := stood.with_.holds.ip ▸ m.base.ipMtu
  refine mtu ▸ (TcpTop.TcpRel.dial_device6 stood.with_.reached.tcp.1 opened six reads last live sent syn).resolve_left fun none_ => ?_
  rw [mtu, none_] at least
  contradiction

/-- **A SYN that TCP held back** was lost for a local network error: it fits every path. -/
theorem held_syn (stood : Stood codeOffsets s n state m g r) (dialled : d ∈ g.dials) (syn : tx.seg.isSyn = true)
    (held : HeldNow s r d tx) :
    ∃ more, .unsentSeg (tcpNameId d.nm) d.toFlow.pair tx more (.refused .localNetwork) true ∈ project r.tcpLog := by
  have plain : tx.seg.header.flags.rst = false := by
    obtain ⟨_, _, _, named, reads, now, -, -, sent, -⟩ := held
    obtain ⟨_, there, _, is⟩ := stood.dial_sent dialled named reads now sent
    exact TcpTop.syn_no_reset reads there is syn
  refine held_back stood dialled plain (fun e there back large => ?_) held
  obtain ⟨_, -, over, floor⟩ := stood.lost.large e there d.toFlow.pair tx large
  have short := TcpTop.TcpRel.lost_syn stood.with_.reached.tcp.1 (nm := tcpNameId d.nm) (pair := d.toFlow.pair) syn
    (stood.with_.records.tcpLog ▸ there) (by
      rcases large with ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ <;> obtain ⟨rfl, -, -, rfl⟩ := back
      exacts [.inl ⟨_, _, rfl⟩, .inl ⟨_, _, rfl⟩, .inr ⟨_, _, _, rfl⟩])
  have least := stood.ip_mtu_least
  cases remote : d.toFlow.pair.remoteSocket.address with
  | v4 => simp only [remote] at floor; omega
  | v6 =>
    have device := held_device6 stood dialled syn held remote
    simp only [remote] at floor
    omega

/-- Over IPv4 TCP loses no segment of text for its size. -/
theorem text_fits (stood : Stood codeOffsets s n state m g r) {a : Std.Array U8 4#usize}
    (four : d.remote.address = .V4 a) : ∀ e ∈ project r.tcpLog, HeldBack (tcpNameId d.nm) d.toFlow.pair tx e →
      ¬ TooLarge d.toFlow.pair tx e := by
  intro e there back large
  obtain ⟨limit, told, over, floor⟩ := stood.lost.large e there d.toFlow.pair tx large
  rw [show d.toFlow.pair.remoteSocket.address = _ from congrArg tcpToAddr four] at floor
  simp only [tcpToAddr] at floor
  have least := stood.ip_mtu_least
  obtain ⟨more, lost⟩ : ∃ more, e = .unsentSeg (tcpNameId d.nm) d.toFlow.pair tx more (.tooLarge limit) true ∨
      ∃ t, e = .pathLimited (tcpNameId d.nm) d.toFlow.pair t limit tx more true := by
    rcases large with ⟨_, more, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, t, _, more, _, rfl⟩ <;>
      obtain ⟨rfl, -, -, rfl⟩ := back <;> cases List.mem_singleton.mp told
    exacts [⟨more, .inl rfl⟩, ⟨more, .inr ⟨t, rfl⟩⟩]
  have ⟨fits, device⟩ := TcpTop.TcpRel.lost_size stood.with_.reached.tcp.1 (congrArg tcpToAddr four)
    (stood.with_.records.tcpLog ▸ there) lost
  have mtu : s.ip.mtu.val = m.base.mtu.val := stood.with_.holds.ip ▸ m.base.ipMtu
  simp only [tcpDeviceMms] at device
  split at device <;> omega

end StackAccept
