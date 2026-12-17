import StackProofs.Top.Glue.PollEntryFailedV6
import LayerJoin.ChainIngress
import LayerJoin.Pair.Merge

/-! A failed neighbour resolution may make both transports owe reports.
The socket set reads UDP first, then tells both transports to resume. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack Machines.Calls
open StackDriven (Frame IpUp IpReq Unreachable Device Refusal TcpEv UdpEv upRouted DrivenEv
  UdpUp TcpUp LinkState IpState ToIp)
open StackDriven.Prepare (networkTakes transportsTakes ipTakes linkTold ipLearns)

set_option autoImplicit false

namespace StackGlue.Poll

section Chain

variable {L U Bl Ab Ab' Rq Rq' Rd Rf Ur Ur' Q A Q' A' N KL KU : Type}
  {lo : layer.Takes L Bl Ab Rf Ur Rq Rd N KL} {up : layer.Takes U Ab Ab' Ur Ur' Rq' Rq N KU}
  {IL : L → List (Ev Bl Ab Rq Ur Rd Rf Q A N) → Prop}
  {IU : U → List (Ev Ab Ab' Rq' Ur' Rq Ur Q' A' N) → Prop}
  {l l₁ l₂ : L} {u u' : U} {pending : layer.Pending Rq}
  {H : List (Ev Bl Ab' Rq' Ur' Rd Rf Q' A' N)}

/-- Transfer the same failure token across the join before any reports are read. -/
private theorem chain_failure {now hop : U64} {okT : U64 → Prop}
    (res : JoinResolution lo up IL IU okT) (clock : okT now)
    (lower : ∀ {s h}, IL s h → ∃ p t, lo.pull s now = ok (p, t) ∧ IL t (h ++ pulled p))
    (pull : lo.pull l now = ok (.Taken, l₁))
    (take : lo.LayerInst.take_failed_v6 l₁ = ok (some hop, l₂))
    (fail : up.LayerInst.failed_v6 u now hop = ok u')
    (live : ChainInv lo up IL IU ⟨l, u, pending⟩ H) :
    ChainInv lo up IL IU ⟨l₂, u', pending⟩ H := by
  obtain ⟨_, _, il, iu, link, eb, ev, ed, eu, ea, eh, dk⟩ := live
  obtain ⟨_, _, read, j⟩ := lower il
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (read.symm.trans pull)
  obtain ⟨_, _, read, jl⟩ := res.takeFailed j
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (read.symm.trans take)
  obtain ⟨_, report, ju⟩ := res.failed hop j take clock iu
  cases Library.ok_inj (report.symm.trans fail)
  refine ⟨_, _, jl, ju, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals simp [dk.lower, dk.upper, dk.resolving, dk.failed, pulled, link.up, link.down,
    link.failed, link.waiting, eb, ev, ed, eu, ea, eh]

/-- Only an upward report crosses the outside of the chain. -/
private theorem chain_report (p : layer.Pulled Ab')
    (step : ∀ {h}, IU u h → IU u' (h ++ pulled p))
    (live : ChainInv lo up IL IU ⟨l, u, pending⟩ H) :
    ChainInv lo up IL IU ⟨l, u', pending⟩ (H ++ pulled p) := by
  obtain ⟨_, _, il, iu, link, eb, ev, ed, eu, ea, eh, dk⟩ := live
  refine ⟨_, _, il, step iu, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals cases p <;> simp [dk.lower, dk.upper, dk.resolving, dk.failed, pulled, link.up,
    link.down, link.failed, link.waiting, eb, ev, ed, eu, ea, eh]

end Chain

variable {R MB : Usize} {TM UM TE UE B G C O U P D A : Type}
variable (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P D A)

local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P D A
local notation "Hosts" => TransportPair TM UM B G C O U P D A
local notation "Udp" => fictionet_layer_udp.Udp UM U P D A
local notation "UdpMem" => udp.fictionet_layer_udpmemoryMemoryInst
local notation "PairOps" => transportsTakes tcp.fictionet_layer_tcpmemoryMemoryInst UdpMem

variable {QN AN QT AT QU AU : Type}
  {IL : Network R MB → List (Ev Frame IpUp IpReq (layer.PairRefusal IpUp Unreachable)
    Device Device QN AN Refusal) → Prop}
  {IT : fictionet_layer_tcp.Tcp TM B G C O → List (TcpEv QT AT) → Prop}
  {IU : fictionet_layer_udp.Udp UM U P D A → List (UdpEv QU AU) → Prop}

local notation "Both" => PairInv upRouted IT IU
local notation "Live" => ChainInv (networkTakes R MB) (PairOps) IL (Both)
local notation "History" => List (DrivenEv QT AT QU AU)

private def udpReport : layer.Pulled UdpUp → layer.Pulled (layer.Either TcpUp UdpUp)
  | .Up r => .Up (.Second r)
  | .Taken => .Taken
  | .Nothing => .Nothing

variable {now : U64}
  (readUdp : ∀ {s h}, IU s h →
    ∃ p t, (udpLayerTakes udp.fictionet_layer_udpmemoryMemoryInst).pull s now = ok (p, t) ∧ IU t (h ++ pulled p))

include readUdp in
private theorem udp_pull_inv {s : Hosts} {mid : Udp} {p : layer.Pulled UdpUp}
    {lower : Network R MB} {pending : layer.Pending IpReq} {H : History}
    (pull : (udpLayerTakes UdpMem).pull s.second now = ok (p, mid))
    (live : Live ⟨lower, s, pending⟩ H) :
    Live ⟨lower, { s with second := mid }, pending⟩ (H ++ pulled (udpReport p)) := by
  refine chain_report _ ?_ live
  rintro _ ⟨_, _, it, iu, merge⟩
  obtain ⟨p', t, read, kept⟩ := readUdp iu
  obtain ⟨e₁, e₂⟩ := Library.ok_pair_inj (read.symm.trans pull)
  subst p' t
  refine ⟨_, _, it, kept, ?_⟩
  cases p with
  | Up r => simpa [udpReport, pulled, Ev.lift, Told.lift] using Merge.second [.up (.record r)] merge (by simp)
  | Nothing | Taken => simpa [udpReport, pulled] using merge

include readUdp in
/-- A UDP error drain leaves the network and TCP untouched. Only UDP
reports are appended to the public history. -/
theorem udp_error_drain_inv {s : Hosts} {start finish : Udp}
    {lower : Network R MB} {pending : layer.Pending IpReq} {H : History}
    (drain : UdpSendErrorDrain UdpMem now start finish)
    (live : Live ⟨lower, { s with second := start }, pending⟩ H) :
    ∃ rs : List UdpUp, Live ⟨lower, { s with second := finish }, pending⟩
      (H ++ rs.map (fun r => .up (.record (.Second r)))) := by
  induction drain generalizing H with
  | done _ => exact ⟨[], by simpa using live⟩
  | @step start _ _ _ _ _ pull _ ih =>
    obtain ⟨p, read⟩ := pull_once_to_pull UdpMem pull
    obtain ⟨rs, kept⟩ := ih (udp_pull_inv tcp udp readUdp
      (s := { s with second := start }) read live)
    cases p with
    | Up r => exact ⟨r :: rs, by simpa [udpReport, pulled] using kept⟩
    | Nothing | Taken => exact ⟨rs, by simpa [udpReport, pulled] using kept⟩

#print axioms udp_error_drain_inv

include readUdp in
/-- Keep the joined invariant in callback order. The three preservation
premises are the network and UDP pull fields of their layer laws at this
clock, and the transport pair's unblocked field. -/
theorem socket_failed_v6_inv {okT : U64 → Prop}
    (law : Machines.Storage.SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    (res : JoinResolution (networkTakes R MB) (PairOps) IL (Both) okT) (clock : okT now)
    (lower : ∀ {s h}, IL s h →
      ∃ p t, (networkTakes R MB).pull s now = ok (p, t) ∧ IL t (h ++ pulled p))
    (resume : ∀ {s : Hosts} {h}, Both s h →
      ∃ t, (PairOps).LayerInst.unblocked s = ok t ∧ Both t h)
    {l₀ l₁ : LinkState} {i₀ i₁ i₂ : IpState R MB} {s s₁ s₂ : Socks}
    {turn : layer.Turn} {control : Control} {hop : U64} {rec : ToIp} {H : History}
    (live : Live ⟨⟨l₀, i₀, control.networkPending⟩, socketPair s turn control.holder,
      control.transportPending⟩ H)
    (pull : StackEffect.linkPull l₀ now = ok (.Up rec, l₁))
    (notice : deliver_link_up_notice i₀ now rec = ok (true, i₁))
    (take : StackEffect.takeResolutionFailure i₁ = ok (some hop, i₂))
    (fail : (socketUpper tcp udp).failed_v6 s now hop = ok s₁)
    (unblock : (socketUpper tcp udp).unblocked s₁ = ok s₂) :
    ∃ rs : List UdpUp,
      Live ⟨⟨l₁, i₂, control.networkPending⟩, socketPair s₂ turn control.holder,
        control.transportPending⟩ (H ++ rs.map (fun r => .up (.record (.Second r)))) := by
  have arrived := deliver_link_up_notice_true_to_arrive notice
  have read : (networkTakes R MB).pull ⟨l₀, i₀, control.networkPending⟩ now =
      ok (.Taken, ⟨l₁, i₁, control.networkPending⟩) :=
    chain_pull_up_done (ipTakes R MB) (ipTakes R MB).LayerInst StackDriven.Prepare.linkTakes
      linkTold (ipLearns R MB) pull arrived rfl
  have taken : (networkTakes R MB).LayerInst.take_failed_v6 ⟨l₁, i₁, control.networkPending⟩ =
      ok (some hop, ⟨l₁, i₂, control.networkPending⟩) :=
    chain_take_failed_v6 (ipTakes R MB) (ipTakes R MB).LayerInst StackDriven.Prepare.linkTakes
      linkTold (ipLearns R MB) take
  obtain ⟨_, failure, drain⟩ := socket_failed_v6_drain tcp udp law turn control.holder fail
  have failed := chain_failure res clock lower read taken failure live
  obtain ⟨rs, reports⟩ := udp_error_drain_inv tcp udp readUdp
    (s := socketPair s₁ turn control.holder) drain failed
  obtain ⟨unblocked, _, _⟩ := pair_unblocked_socket_eq tcp udp turn control.holder unblock
  obtain ⟨_, _, il, iu, kept⟩ := reports
  obtain ⟨_, read, iu'⟩ := resume iu
  cases Library.ok_inj (read.symm.trans unblocked)
  exact ⟨rs, _, _, il, iu', kept⟩

#print axioms socket_failed_v6_inv

end StackGlue.Poll
