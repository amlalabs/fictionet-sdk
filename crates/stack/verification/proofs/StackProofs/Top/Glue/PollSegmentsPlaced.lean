import IpLayer.Top.HeaderMost
import IpLayer.Top.Runs.LinkRefused
import LinkLayer.Top.Form.PacketOfFrame
import RfcFormIpReading
import RfcFormLinkReading
import RfcFormTcpSettle.Form
import LayerJoin.Recorded
import StackProofs.Lemmas.RefusedSends
import StackProofs.Lemmas.TookMem
import StackProofs.Top.Glue.PollPublicPollJoinNoUnit
import TcpLayer.Top.Join.SettleSpec

/-! # Where a segment of TCP's record is on the records of IP and Link

In one native step the transports hand IP at most one SEND, or TCP hands none. So a segment that TCP has on record as sent
crossed as a unit, and one that it has as refused for a reason that only the link has is the SEND on IP's record that Link
refused in that very step, for the hop IP named. One refused for its size is longer than the limit it was told, which
is no less than the floor of a path (`SegmentsPlaced.of_step`). It holds of steps in a row (`.append`). -/

open Aeneas Aeneas.Std Result fictionet_core
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopJoin (project LayerEvSettle TcpSettleEv)
open LinkLayerForm IpLayerTop

set_option autoImplicit false

namespace StackGlue.Poll

/-- IP has a SEND of TCP between the ends of `pair` on record as refused by the link for `why`, for the next hop `hop`. -/
def IpRefused (c : fictionet_layer_ip.Config) (log : List IpNativeRoutedEv) (why : StackBoundary.SendRefusal)
    (pair : Lookup.Pair HostForm.Address) (hop : List UInt8) : Prop :=
  ∃ e ∈ log, ∃ asked bytes tos, .request (RfcFormIpReading.ipRequestOf asked) ∈ ipNativeRoutedAbove c e ∧
    asked.protocol = 6#u8 ∧ tcpToAddr asked.source = pair.localSocket.address ∧
    tcpToAddr asked.destination = pair.remoteSocket.address ∧
    .request hop bytes tos ∈ ipNativeRoutedDown c e ∧ .refused why ∈ ipNativeRoutedUp c e

/-- Link has a SEND of `bytes` octets to `hop` on record as refused for `why`. -/
def LinkRefused (c : _root_.Link.Calls.Config) (log : List LinkConfigEv) (why : StackBoundary.SendRefusal)
    (hop : List UInt8) (bytes : Nat) : Prop :=
  ∃ e ∈ log, .sendRequest hop bytes ∈ (linkConfigRfc c).above e ∧ .sendRefused why ∈ (linkConfigRfc c).up e

/-- `e` is a segment `tx` of the connection of `pair` that was refused for its size. -/
def TooLarge (pair : Lookup.Pair HostForm.Address) (tx : Tx) (e : CallsEv fictionet_interface_datagrams.IcmpMessage) :
    Prop :=
  (∃ nm more limit lost, e = .unsentSeg nm pair tx more (.tooLarge limit) lost) ∨
  (∃ nm more lost, e = .unsentSeg nm pair tx more (.refused .tooLarge) lost) ∨
  ∃ nm t limit more lost, e = .pathLimited nm pair t limit tx more lost

/-- `e` names a limit that is less than `tx` has, and with the header no less than the floor of a path to `remote` from a
device of `mtu`. -/
def OverNamed (mtu : Nat) (remote : HostForm.Address) (tx : Tx) (e : CallsEv fictionet_interface_datagrams.IcmpMessage) :
    Prop :=
  ∃ limit, .sizeRefusal limit ∈ e.below ∧ limit < tx.bytes.length ∧ match remote with
    | .v4 _ => min mtu 552 ≤ limit + 20
    | .v6 _ => min mtu 1280 ≤ limit + 40

/-- An item that asks the layer below to send, with the octets or without. -/
def asksSend {R F : Type} : Item R F → Bool
  | .refusal _ => false
  | _ => true

/-- `H` hands IP at most one SEND, and a limit that it takes is one that the packet is over. -/
def OneSend (mtu : Nat) {Bl Ab Rq Ur Rf Q A : Type} (H : List (Calls.Ev Bl Ab Rq Ur
    (fictionet_interface_datagrams.IpSend U32 Unit) Rf Q A fictionet_interface_datagrams.SendRefusal)) : Prop :=
  (downs H).countP asksSend ≤ 1 ∧ ∀ most, .unsent (.TooLarge most) ∈ H → ∃ rq, .down (.request rq) ∈ H ∧ OverMost mtu rq most

section OneRequest

variable {Bl Ab Rq Ur Rd Rf Q A N Ab' Rq' Ur' Q' A' : Type} {ip : List (Calls.Ev Bl Ab Rd Rf Rq Ur Q A N)}
  {H : List (Calls.Ev Ab Ab' Rq' Ur' Rd Rf Q' A' N)} {ci : Q → Bool} {ai : A → Bool}

/-- Where IP was asked to send nothing, the transports asked for nothing. -/
theorem NoUnitAbove.no_request (none_ : NoUnitAbove ip) (upper : LinkedRecords (Calls.unlesson ci ai ip) H) (asked : Rd) :
    .down (.request asked) ∉ H := fun here => by
  have there : .request asked ∈ aboves (Calls.unlesson ci ai ip) :=
    upper.down ▸ List.mem_map.mpr ⟨_, List.mem_filterMap.mpr ⟨_, here, rfl⟩, rfl⟩
  exact none_.unlesson.2 asked (mem_aboves.mp there)

private theorem requests_le (H : List (Calls.Ev Ab Ab' Rq' Ur' Rd Rf Q' A' N)) :
    (StackAccept.requests H).length ≤ (downs H).countP asksSend := by
  induction H with
  | nil => exact Nat.le_refl _
  | cons e _ ih => rcases e with _ | _ | _ | _ | _ | (_ | _ | _) <;>
    simp only [StackAccept.requests, downs, List.filterMap_cons, Ev.asDown, List.countP_cons, asksSend, List.length_cons] at ih ⊢
        <;> grind

end OneRequest

/-- The transports asked IP at most once for a SEND without the octets. -/
theorem one_request {mtu : Nat} {Bl Ab Rq Ur Ab' Rq' Ur' Rf Q A Q' A' : Type}
    {ip : List (Calls.Ev Bl Ab (fictionet_interface_datagrams.IpSend U32 Unit) Rf Rq Ur Q A
        fictionet_interface_datagrams.SendRefusal)}
    {H : List (Calls.Ev Ab Ab' Rq' Ur' (fictionet_interface_datagrams.IpSend U32 Unit) Rf Q' A'
      fictionet_interface_datagrams.SendRefusal)} {ci : Q → Bool} {ai : A → Bool} (one : NoUnitAbove ip ∨ OneSend mtu H)
    (upper : LinkedRecords (unlesson ci ai ip) H) : (StackAccept.requests H).length ≤ 1 := by
  rcases one with none_ | one
  · rw [StackAccept.requests, List.filterMap_eq_nil_iff.mpr]
    · exact Nat.zero_le _
    · intro e here
      rcases e with _ | _ | _ | _ | _ | (_ | _ | _) <;> first | rfl | exact (none_.no_request upper _ here).elim
  · exact (requests_le H).trans one.1

/-- Where the segments of TCP's steps `tcpLog`, in which `tcp` crossed, are in the steps of IP and Link beside them. -/
structure SegmentsPlaced (c : fictionet_layer_ip.Config) (l : _root_.Link.Calls.Config) (tcpLog : List TcpSettleEv)
    (tcp : List LayerEvSettle) (ipLog : List IpNativeRoutedEv) (linkLog : List LinkConfigEv) : Prop where
  gave : ∀ e, .host e ∈ project tcpLog → ∀ d ∈ e.down, ∃ asked octets,
    .unit asked octets ∈ downs tcp ∧ tcpReading.down (.unit asked octets) d
  refused : ∀ nm pair tx more lost r why, .unsentSeg nm pair tx more r lost ∈ project tcpLog →
    IpRefusal.below (Message := fictionet_interface_datagrams.IcmpMessage) r = .sendError why → OfLink why →
    ∃ hop bytes, IpRefused c ipLog why pair hop ∧ LinkRefused l linkLog why hop bytes
  large : ∀ e ∈ project tcpLog, ∀ pair tx, TooLarge pair tx e →
    OverNamed c.mtu.val pair.remoteSocket.address tx e

section

variable {c : fictionet_layer_ip.Config} {l : _root_.Link.Calls.Config} {tcpLog tcpLog' : List TcpSettleEv}
  {tcp tcp' : List LayerEvSettle} {ipLog ipLog' : List IpNativeRoutedEv} {linkLog linkLog' : List LinkConfigEv}

/-- Steps of the other layers alone. -/
theorem SegmentsPlaced.of_none : SegmentsPlaced c l [] tcp ipLog linkLog :=
  ⟨fun _ here => (List.not_mem_nil here).elim, fun _ _ _ _ _ _ _ here => (List.not_mem_nil here).elim,
    fun _ here => (List.not_mem_nil here).elim⟩

theorem IpRefused.mono {why : StackBoundary.SendRefusal} {pair : Lookup.Pair HostForm.Address} {hop : List UInt8}
    (refused : IpRefused c ipLog why pair hop) (sub : ipLog ⊆ ipLog') : IpRefused c ipLog' why pair hop :=
  let ⟨e, here, asked⟩ := refused; ⟨e, sub here, asked⟩

theorem LinkRefused.mono {why : StackBoundary.SendRefusal} {hop : List UInt8} {bytes : Nat}
    (refused : LinkRefused l linkLog why hop bytes) (sub : linkLog ⊆ linkLog') : LinkRefused l linkLog' why hop bytes :=
  let ⟨e, here, asked⟩ := refused; ⟨e, sub here, asked⟩

theorem SegmentsPlaced.append (first : SegmentsPlaced c l tcpLog tcp ipLog linkLog)
    (next : SegmentsPlaced c l tcpLog' tcp' ipLog' linkLog') :
    SegmentsPlaced c l (tcpLog ++ tcpLog') (tcp ++ tcp') (ipLog ++ ipLog') (linkLog ++ linkLog') where
  gave e here d down := by
    rw [TcpLayerTopJoin.project_append] at here
    rw [downs_append]
    rcases List.mem_append.mp here with here | here
    · obtain ⟨asked, octets, crossed, read⟩ := first.gave e here d down
      exact ⟨asked, octets, List.mem_append_left _ crossed, read⟩
    · obtain ⟨asked, octets, crossed, read⟩ := next.gave e here d down
      exact ⟨asked, octets, List.mem_append_right _ crossed, read⟩
  refused nm pair tx more lost r why here reads own := by
    rw [TcpLayerTopJoin.project_append] at here
    rcases List.mem_append.mp here with here | here
    · obtain ⟨hop, bytes, ip, link⟩ := first.refused nm pair tx more lost r why here reads own
      exact ⟨hop, bytes, ip.mono (List.subset_append_left ..), link.mono (List.subset_append_left ..)⟩
    · obtain ⟨hop, bytes, ip, link⟩ := next.refused nm pair tx more lost r why here reads own
      exact ⟨hop, bytes, ip.mono (List.subset_append_right ..), link.mono (List.subset_append_right ..)⟩
  large e here pair tx refused := by
    rw [TcpLayerTopJoin.project_append] at here
    rcases List.mem_append.mp here with here | here
    · exact first.large e here pair tx refused
    · exact next.large e here pair tx refused

end

/-! ## What the link refused of IP -/

private def hopDown : FictionetSpec.Ip.Host.Whole.Down → Option (List UInt8 × Nat)
  | .request hop bytes _ => some (hop, bytes)
  | _ => none

private def whyBelow : FictionetSpec.Ip.Host.Whole.Below → Option StackBoundary.SendRefusal
  | .unsent why => some why
  | _ => none

private def hopAsked : _root_.Link.Calls.Above → Option (List UInt8 × Nat)
  | .sendRequest hop bytes => some (hop, bytes)
  | _ => none

private def whyUp : _root_.Link.Calls.Up → Option StackBoundary.SendRefusal
  | .sendRefused why => some why
  | _ => none

private theorem no_hop (frames : List StackBoundary.Frame) :
    (frames.map FictionetSpec.Ip.Host.Whole.Down.frame).filterMap hopDown = [] :=
  List.filterMap_eq_nil_iff.mpr fun _ here => by obtain ⟨_, -, rfl⟩ := List.mem_map.mp here; rfl

private theorem ip_pairs {c : fictionet_layer_ip.Config} {e : IpNativeRoutedEv} {st st' : IpEvolvedState}
    (step : IpNativeRoutedStep c st e st') :
    ((ipNativeRoutedDown c e).filterMap hopDown).length = ((ipNativeRoutedBelow c e).filterMap whyBelow).length := by
  cases e with
  | evolved e => cases e with
    | normal e | routed e | taken e | routedWrap4 e | routedWrap6 e => cases e <;> first
        | rfl
        | exact congrArg List.length (no_hop _)
    | configuredReconfig6 e =>
      obtain ⟨⟨-, -, -, -, ⟨_, rfl, -⟩ | ⟨_, rfl, -⟩⟩, -⟩ := step <;> rfl
    | _ => rfl
  | routedRedirect4 _ k => cases k <;> rfl
  | _ => rfl

private theorem link_pairs {c : _root_.Link.Calls.Config} {e : LinkConfigEv} {cs cs' : LinkConfigState}
    (notices : ∀ u ∈ cs.state.nd.owedUp, LinkMtu.Notice u) (step : LinkConfigStep c cs e cs') :
    (((linkConfigRfc c).above e).filterMap hopAsked).length = (((linkConfigRfc c).up e).filterMap whyUp).length := by
  cases e with
  | normal e => cases e with
    | station e => cases e with
      | ip _ _ out => cases out <;> rfl
      | _ => rfl
    | bareIpIn _ out => cases out <;> rfl
    | up u =>
      obtain ⟨⟨_, owed, -⟩, -⟩ := step
      have notice := notices u (owed ▸ List.mem_cons_self)
      cases u <;> first | rfl | exact notice.elim
    | _ => rfl
  | _ => rfl

theorem zip_flatMap {α β γ : Type} {f : α → List β} {g : α → List γ} (l : List α)
    (same : ∀ e ∈ l, (f e).length = (g e).length) :
    (l.flatMap f).zip (l.flatMap g) = l.flatMap fun e => (f e).zip (g e) := by
  induction l with
  | nil => rfl
  | cons e es ih =>
    simp only [List.flatMap_cons, List.zip_append (same e List.mem_cons_self),
      ih fun e' later => same e' (List.mem_cons_of_mem _ later)]

theorem forall₂_filterMap {α β γ : Type} {R : α → β → Prop} {f : α → Option γ} {g : β → Option γ}
    (same : ∀ x y, R x y → f x = g y) {xs : List α} {ys : List β} (read : List.Forall₂ R xs ys) :
    xs.filterMap f = ys.filterMap g := by
  induction read with
  | nil => rfl
  | cons one _ ih => rw [List.filterMap_cons, List.filterMap_cons, same _ _ one, ih]

/-- **What IP asked of Link and had refused** is on Link's record, for the same hop, size and reason. -/
theorem link_side {c : fictionet_layer_ip.Config} {l : _root_.Link.Calls.Config} {ipLog : List IpNativeRoutedEv}
    {linkLog : List LinkConfigEv} {ip doneIp : List (Calls.Ev ..)} {link doneLink : List (Calls.Ev ..)} (linked : LinkedRecords link ip)
    (ipSteps : ∀ e ∈ ipLog, ∃ st st', IpNativeRoutedStep c st e st')
    (linkSteps : ∀ e ∈ linkLog, ∃ cs cs', (∀ u ∈ cs.state.nd.owedUp, LinkMtu.Notice u) ∧ LinkConfigStep l cs e cs')
    (below : ipLog.flatMap (ipNativeRoutedBelow c) = tookBelow RfcFormIpReading.ipReading doneIp ip)
    (down : List.Forall₂ RfcFormIpReading.ipReading.down (downs ip) (ipLog.flatMap (ipNativeRoutedDown c)))
    (above : linkLog.flatMap (linkConfigRfc l).above = tookAbove _root_.Link.Calls.linkReading doneLink link)
    (up : List.Forall₂ _root_.Link.Calls.linkReading.up (ups link) (linkLog.flatMap (linkConfigRfc l).up))
    {e : IpNativeRoutedEv} (here : e ∈ ipLog) {hop : List UInt8} {bytes tos : Nat}
    {why : StackBoundary.SendRefusal} (asked : ipNativeRoutedDown c e = [.request hop bytes tos])
    (answer : ipNativeRoutedBelow c e = [.unsent why]) : LinkRefused l linkLog why hop bytes := by
  have hops : (ipLog.flatMap (ipNativeRoutedDown c)).filterMap hopDown =
      (linkLog.flatMap (linkConfigRfc l).above).filterMap hopAsked := by
    rw [above, tookAbove_filterMap (g := fun | .request rq => some (_root_.Link.Calls.linkAddressOf rq.next_hop, rq.bytes.val) | _ => none)
      (by intro _ x; cases x with | call q => cases q <;> (try rename_i a; cases a) <;> rfl | _ => rfl) rfl, linked.down, List.filterMap_map]
    refine (forall₂_filterMap (fun x y read => ?_) down).symm
    cases x <;> cases y <;> first | exact read.elim | rfl | rename_i rq _ _ _
    exact congrArg some (Prod.ext (Eq.trans (by cases rq.next_hop <;> rfl) read.1.symm) read.2.1.symm)
  have whys : (ipLog.flatMap (ipNativeRoutedBelow c)).filterMap whyBelow =
      (linkLog.flatMap (linkConfigRfc l).up).filterMap whyUp := by
    rw [below, tookBelow_filterMap (g := fun | .never f => some (RfcFormIpReading.ipSendRefusalOf f) | _ => none)
      (by intro _ x; cases x with
          | record x => rcases x with (_ | _ | _) | _ | _ | _ <;> rfl
          | never => rfl) (fun _ => ⟨rfl, rfl, rfl⟩) _ _ fun _ _ => rfl]
    refine Eq.trans ?_ (forall₂_filterMap (f := fun | .never f => some (RfcFormIpReading.ipSendRefusalOf f) | _ => none)
      (fun x y read => ?_) up)
    · rw [linked.up, List.filterMap_map]
      exact List.filterMap_congr fun x _ => by cases x <;> rfl
    · cases x with
      | record r => rcases r with (_ | _ | _) | _ | _ | _ <;> cases read <;> rfl
      | answer a => cases a <;> cases read <;> rfl
      | never f => cases read; cases f <;> rfl
  have pairs := zip_flatMap ipLog (f := fun e => (ipNativeRoutedDown c e).filterMap hopDown)
    (g := fun e => (ipNativeRoutedBelow c e).filterMap whyBelow) fun e here => let ⟨_, _, step⟩ := ipSteps e here; ip_pairs step
  simp only [← List.filterMap_flatMap, hops, whys] at pairs
  simp only [List.filterMap_flatMap, zip_flatMap linkLog fun e here => let ⟨_, _, notices, step⟩ := linkSteps e here; link_pairs notices step] at pairs
  have pair : ((hop, bytes), why) ∈ ipLog.flatMap fun e =>
      ((ipNativeRoutedDown c e).filterMap hopDown).zip ((ipNativeRoutedBelow c e).filterMap whyBelow) :=
    List.mem_flatMap.mpr ⟨e, here, by simp [asked, answer, hopDown, whyBelow]⟩
  rw [← pairs] at pair
  obtain ⟨e, there, both⟩ := List.mem_flatMap.mp pair
  obtain ⟨one, two⟩ := List.of_mem_zip both
  obtain ⟨a, upper, isHop⟩ := List.mem_filterMap.mp one
  obtain ⟨u, told, isWhy⟩ := List.mem_filterMap.mp two
  cases a <;> cases isHop
  cases u <;> cases isWhy
  exact ⟨e, there, upper, told⟩

/-! ## One step -/

private theorem two_downs {α β : Type} {f : α → List β} {a b : α} : ∀ {xs : List α}, a ∈ xs → b ∈ xs → a ≠ b → f a ≠ [] →
    f b ≠ [] → 2 ≤ (xs.flatMap f).length
  | x :: xs, one, two, other, some₁, some₂ => by
    have more {c} (here : c ∈ xs) (some_ : f c ≠ []) : 0 < (xs.flatMap f).length :=
      List.length_pos_iff.mpr fun none_ => some_ (List.flatMap_eq_nil_iff.mp none_ c here)
    rw [List.flatMap_cons, List.length_append]
    rcases List.mem_cons.mp one with isA | one <;> rcases List.mem_cons.mp two with isB | two
    · exact absurd (isA.trans isB.symm) other
    · have := more two some₂; have := List.length_pos_iff.mpr (isA ▸ some₁); omega
    · have := more one some₁; have := List.length_pos_iff.mpr (isB ▸ some₂); omega
    · have := two_downs one two other some₁ some₂; omega

/-- An event that took the error of a SEND put the unit on record as handed down. -/
private theorem down_of_error {e : CallsEv fictionet_interface_datagrams.IcmpMessage}
    {why : fictionet_interface_datagrams.SendRefusal} (took : (tcpRefusalOf why).below ∈ e.below) :
    e.down ≠ [] ∧ ∀ e', e ≠ .host e' := by
  cases e with
  | host e =>
    obtain ⟨b, -, is⟩ := List.mem_map.mp took
    cases b with
    | conn _ x => cases x <;> cases why <;> cases is
    | _ => cases why <;> cases is
  | _ => cases why <;> simp [CallsEv.below, CallsEv.down, tcpRefusalOf, IpRefusal.below] at took ⊢

/-- **One native step** places the segments of its own: `xs` crossed each layer, joined as in the stack, IP was asked for
at most one SEND, and a SEND that TCP asked for without octets got its error. -/
theorem SegmentsPlaced.of_step {Ab Rq Ur Q A : Type} {c : fictionet_layer_ip.Config} {l : _root_.Link.Calls.Config}
    {tcpLog : List TcpSettleEv} {ipLog : List IpNativeRoutedEv} {linkLog : List LinkConfigEv}
    {tcp doneTcp : List LayerEvSettle} {ip doneIp : List (Calls.Ev ..)} {link doneLink : List (Calls.Ev ..)}
    {udp : List (Calls.Ev _ Ab Rq Ur _ _ Q A _)} {H : List (Calls.Ev ..)} {num : layer.Routed _} {n₁ n₂ : U8}
    {ci : _ → Bool} {ai : _ → Bool}
    (tcpBelow : (project tcpLog).flatMap CallsEv.below = tookBelow TcpLayerTopJoin.tcpReadingWithSettle doneTcp tcp)
    (tcpDown : List.Forall₂ tcpReading.down (downs tcp) ((project tcpLog).flatMap CallsEv.down))
    (ipSteps : ∀ e ∈ ipLog, ∃ st st', IpNativeRoutedStep c st e st')
    (linkSteps : ∀ e ∈ linkLog, ∃ cs cs', (∀ u ∈ cs.state.nd.owedUp, LinkMtu.Notice u) ∧ LinkConfigStep l cs e cs')
    (ipBelow : ipLog.flatMap (ipNativeRoutedBelow c) = tookBelow RfcFormIpReading.ipReading doneIp ip)
    (ipAbove : ipLog.flatMap (ipNativeRoutedAbove c) = tookAbove RfcFormIpReading.ipReading doneIp ip)
    (ipUp : List.Forall₂ RfcFormIpReading.ipReading.up (ups ip) (ipLog.flatMap (ipNativeRoutedUp c)))
    (ipDown : List.Forall₂ RfcFormIpReading.ipReading.down (downs ip) (ipLog.flatMap (ipNativeRoutedDown c)))
    (linkAbove : linkLog.flatMap (linkConfigRfc l).above = tookAbove _root_.Link.Calls.linkReading doneLink link)
    (linkUp : List.Forall₂ _root_.Link.Calls.linkReading.up (ups link) (linkLog.flatMap (linkConfigRfc l).up))
    (lower : LinkedRecords link ip) (upper : LinkedRecords (unlesson ci ai ip) H) (merged : Merge num n₁ n₂ H tcp udp)
    (answered : ∀ asked, .down (.request asked) ∈ tcp → ∃ why, .unsent why ∈ tcp)
    (one : NoUnitAbove ip ∨ OneSend c.mtu.val H) : SegmentsPlaced c l tcpLog tcp ipLog linkLog := by
  have handed {x} (crossed : x ∈ downs tcp) : (x.lift layer.PairRefusal.Refused).asked ∈ aboves ip := by
    have there : (x.lift layer.PairRefusal.Refused).asked ∈ aboves (unlesson ci ai ip) := by
      rw [upper.down]
      exact List.mem_map_of_mem (merged.downs_first.subset (List.mem_map_of_mem crossed))
    rw [aboves_unlesson] at there
    exact List.mem_of_mem_filter there
  have item {e d} (here : e ∈ project tcpLog) (down : d ∈ e.down) :
      ∃ x ∈ downs tcp, tcpReading.down x d ∧ OneSend c.mtu.val H := by
    obtain ⟨x, crossed, read⟩ := LinkMtu.forall₂_mem_left tcpDown.flip (List.mem_flatMap.mpr ⟨e, here, down⟩)
    refine ⟨x, crossed, read, one.resolve_left fun none_ => ?_⟩
    cases x with
    | unit => exact none_.1 _ _ (mem_aboves.mp (handed crossed))
    | request => exact none_.2 _ (mem_aboves.mp (handed crossed))
    | refusal => cases d <;> exact read.elim
  have asks {F : Type} {give : _ → F} {x} (crossed : x ∈ downs tcp) : asksSend (x.lift give) = true := by
    obtain ⟨d, -, read⟩ := LinkMtu.forall₂_mem_left tcpDown crossed
    cases x with
    | refusal => cases d <;> exact read.elim
    | _ => rfl
  have lone {x y} (crossed : x ∈ downs tcp) (one : (downs H).countP asksSend ≤ 1) (there : y ∈ downs H)
      (asked : asksSend y = true) :
      x.lift layer.PairRefusal.Refused = y := by
    have same := List.mem_filter.mpr ⟨merged.downs_first.subset (List.mem_map_of_mem crossed), asks crossed⟩
    have there := List.mem_filter.mpr ⟨there, asked⟩
    rw [List.countP_eq_length_filter] at one
    obtain ⟨j, is⟩ := List.length_eq_one_iff.mp (Nat.le_antisymm one (List.length_pos_of_mem there))
    rw [is, List.mem_singleton] at same there
    exact same.trans there.symm
  have refusedFor {e} {b : HostCalls.CallsBelow _} (here : e ∈ project tcpLog) (told : b ∈ e.below)
      (error : (∃ why, b = .sendError why) ∨ ∃ limit, b = .sizeRefusal limit) :
      ∃ f, .unsent f ∈ tcp ∧ b = (tcpRefusalOf f).below := by
    have took : b ∈ (project tcpLog).flatMap CallsEv.below := List.mem_flatMap.mpr ⟨_, here, told⟩
    rw [tcpBelow] at took
    rcases mem_tookBelow took with ⟨x, came_, _, is⟩ | ⟨_, no | no | no⟩
    · cases x with
      | never f => exact ⟨f, mem_came_never.mp came_, is⟩
      | record r => rcases error with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rcases r with (_ | _) | _ <;> cases is
    · cases no
    all_goals
      cases no
      rcases error with ⟨_, no⟩ | ⟨_, no⟩ <;> cases no
  -- What IP has on record of a segment that TCP has as refused by the link.
  have refusal {e d} {b : HostCalls.CallsBelow _} (here : e ∈ project tcpLog) (down : d ∈ e.down) (told : b ∈ e.below)
      (error : ∃ why, b = .sendError why) :
      ∃ x, tcpReading.down x d ∧ ∃ f, b = (tcpRefusalOf f).below ∧ ∃ e' ∈ ipLog,
        .refused (RfcFormIpReading.ipSendRefusalOf f) ∈ ipNativeRoutedUp c e' ∧
        (∀ req, .request req ∈ ipNativeRoutedAbove c e' → ∃ rq, x = .request rq ∧ req = RfcFormIpReading.ipRequestOf rq) ∧
        ∀ req, .send req ∈ ipNativeRoutedAbove c e' → ∃ rq octets, x = .unit rq octets ∧
          req = RfcFormIpReading.ipSendOf rq (RfcFormIpReading.ipWire octets) := by
    obtain ⟨x, crossed, read, one, -⟩ := item here down
    obtain ⟨f, among, is⟩ := refusedFor here told (.inl error)
    have told : .never f ∈ ups ip := by
      have came_ : .never f ∈ ups (unlesson ci ai ip) := by
        rw [upper.up]
        exact List.mem_map.mpr ⟨_, mem_came_never.mpr (merged.first_sublist.subset (List.mem_map_of_mem among)), rfl⟩
      rw [ups_unlesson] at came_
      exact List.mem_of_mem_filter came_
    obtain ⟨u, gave, refused⟩ := LinkMtu.forall₂_mem_left ipUp told
    obtain ⟨e', ran, up⟩ := List.mem_flatMap.mp gave
    obtain rfl : u = .refused (RfcFormIpReading.ipSendRefusalOf f) := by
      cases u <;> first | exact refused.elim | exact congrArg _ refused
    have asked {w} (there : w ∈ aboves (unlesson ci ai ip)) (asks : ∀ why, w ≠ .refusal why) :
        (x.lift layer.PairRefusal.Refused).asked = w := by
      rw [upper.down] at there
      obtain ⟨i, among, rfl⟩ := List.mem_map.mp there
      exact congrArg Item.asked (lone crossed one among (by cases i <;> first | rfl | exact absurd rfl (asks _)))
    have given {a} (above : a ∈ ipNativeRoutedAbove c e') : a ∈ tookAbove RfcFormIpReading.ipReading doneIp ip :=
      ipAbove ▸ List.mem_flatMap.mpr ⟨e', ran, above⟩
    refine ⟨x, read, f, is, e', ran, up, fun req above => ?_, fun req above => ?_⟩
    · obtain ⟨w, there, _, is⟩ := (mem_tookAbove (given above)).resolve_right nofun
      cases w with
      | request rq =>
        cases is
        have := asked (w := .request rq) (by rw [aboves_unlesson]; exact List.mem_filter.mpr ⟨there, rfl⟩) (fun _ no => by cases no)
        cases x <;> cases this
        exact ⟨_, rfl, rfl⟩
      | unit => cases is
      | refusal why => rcases why with ((_ | _) | _) | _ <;> cases is
      | call q => cases q <;> (try rename_i a; cases a) <;> cases is
    · obtain ⟨w, there, _, is⟩ := (mem_tookAbove (given above)).resolve_right nofun
      cases w with
      | request => cases is
      | unit rq octets =>
        cases is
        have := asked (w := .unit rq octets) (by rw [aboves_unlesson]; exact List.mem_filter.mpr ⟨there, rfl⟩)
            (fun _ no => by cases no)
        cases x <;> cases this
        exact ⟨_, _, rfl, rfl⟩
      | refusal why => rcases why with ((_ | _) | _) | _ <;> cases is
      | call q => cases q <;> (try rename_i a; cases a) <;> cases is
  constructor
  · intro e here d down
    obtain ⟨x, crossed, read, most, -⟩ := item here down
    cases x with
    | unit asked octets => exact ⟨asked, octets, crossed, read⟩
    | refusal => cases d <;> exact read.elim
    | request asked =>
      obtain ⟨_, among, is⟩ := List.mem_filterMap.mp crossed
      obtain ⟨why, error⟩ := answered asked (by cases ‹Calls.Ev ..› <;> cases is; exact among)
      obtain ⟨_, took⟩ := never_mem_tookBelow (rd := TcpLayerTopJoin.tcpReadingWithSettle) (done := doneTcp) error
      rw [← tcpBelow] at took
      obtain ⟨e', there, took⟩ := List.mem_flatMap.mp took
      obtain ⟨some_, other⟩ := down_of_error took
      have two := two_downs here there (Ne.symm (other e)) (List.ne_nil_of_mem down) some_
      have less := merged.downs_first.countP_le (p := asksSend)
      rw [← tcpDown.length_eq] at two
      rw [List.countP_eq_length.mpr (by rintro _ here; obtain ⟨_, among, rfl⟩ := List.mem_map.mp here; exact asks among),
        List.length_map] at less
      omega
  · intro nm pair tx more lost r why here reads own
    obtain ⟨x, read, f, is, e, ran, up, request, -⟩ :=
      refusal here (List.mem_singleton_self _) (List.mem_singleton_self _) ⟨_, reads⟩
    obtain rfl : RfcFormIpReading.ipSendRefusalOf f = why := by rw [reads] at is; cases f <;> cases is <;> rfl
    obtain ⟨_, _, step⟩ := ipSteps e ran
    obtain ⟨req, hop, bytes, tos, above, down, below⟩ := step.link_refused own up
    obtain ⟨rq, rfl, rfl⟩ := request req (above ▸ List.mem_singleton_self _)
    exact ⟨hop, bytes, ⟨e, ran, rq, bytes, tos, above ▸ List.mem_singleton_self _, read.2.2.1, read.1, read.2.1,
      down ▸ List.mem_singleton_self _, up⟩, link_side lower ipSteps linkSteps ipBelow ipDown linkAbove linkUp ran down below⟩
  · intro e here pair tx large
    obtain ⟨more, down, b, told, error⟩ : ∃ more, .conn pair.localSocket.address pair.remoteSocket.address
        (.segment tx.bytes tx.ect tx.dontFragment more) ∈ e.down ∧
        ∃ b ∈ e.below, b = .sendError .tooLarge ∨ ∃ limit, b = .sizeRefusal limit := by
      rcases large with ⟨_, more, limit, _, rfl⟩ | ⟨_, more, _, rfl⟩ | ⟨_, _, limit, more, _, rfl⟩
      · exact ⟨more, .head _, _, .head _, .inr ⟨limit, rfl⟩⟩
      · exact ⟨more, .head _, _, .head _, .inl rfl⟩
      · exact ⟨more, .head _, _, .head _, .inr ⟨limit, rfl⟩⟩
    obtain ⟨x, crossed, read, one, named⟩ := item here down
    obtain ⟨f, among, rfl⟩ := refusedFor here told (error.imp_left fun is => ⟨_, is⟩)
    obtain ⟨most, rfl⟩ : ∃ most, f = .TooLarge most := by
      cases f <;> first | exact ⟨_, rfl⟩ | (rcases error with no | ⟨_, no⟩ <;> cases no)
    obtain ⟨rq, there, over⟩ := named most (merged.first_sublist.subset (List.mem_map_of_mem among))
    have same := lone crossed one (List.mem_filterMap.mpr ⟨_, there, rfl⟩) rfl
    cases x <;> cases same
    refine ⟨_, told, over.1.trans_eq read.2.2.2.2.2.2.2, ?_⟩
    have floor := over.2
    rw [← read.2.1]
    cases to_ : rq.destination <;> rw [to_] at floor <;> exact floor

end StackGlue.Poll
