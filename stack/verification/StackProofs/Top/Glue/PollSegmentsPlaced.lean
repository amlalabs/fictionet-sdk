import IpLayer.Top.Runs.Limit4
import IpLayer.Top.Runs.LinkRefused
import LinkLayer.Top.Form.PacketOfFrame
import RfcFormIpReading
import RfcFormLinkReading
import RfcFormTcpSettle.Form
import LayerJoin.Recorded
import StackProofs.Lemmas.TookMem
import StackProofs.Top.Glue.PollPublicPollJoinNoUnit
import TcpLayer.Top.Join.SettleSpec

/-! # Where a segment of TCP's record is on the records of IP and Link

In one native step the transports hand IP at most one SEND, or TCP hands none. So a segment that TCP has on record as sent
crossed as a unit, and one that it has as refused for a reason that only the link has is the SEND on IP's record that Link
refused in that very step, for the hop IP named. One refused for its size over IPv4 has more than 48 octets, or Link refused it so, with
its header (`SegmentsPlaced.of_step`). It holds of steps in a row (`.append`). -/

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
def TooLarge (pair : Lookup.Pair HostForm.Address) (tx : Tx) (e : CallsEv fictionet_interface_datagrams.IcmpMessage) : Prop :=
  (∃ nm more limit lost, e = .unsentSeg nm pair tx more (.tooLarge limit) lost) ∨
  (∃ nm more lost, e = .unsentSeg nm pair tx more (.refused .tooLarge) lost) ∨
  ∃ nm t limit more lost, e = .pathLimited nm pair t limit tx more lost

/-- Where the segments of TCP's steps `tcpLog`, in which `tcp` crossed, are in the steps of IP and Link beside them. -/
structure SegmentsPlaced (c : fictionet_layer_ip.Config) (l : _root_.Link.Calls.Config) (tcpLog : List TcpSettleEv)
    (tcp : List LayerEvSettle) (ipLog : List IpNativeRoutedEv) (linkLog : List LinkConfigEv) : Prop where
  gave : ∀ e, .host e ∈ project tcpLog → ∀ d ∈ e.down, ∃ asked octets,
    .unit asked octets ∈ downs tcp ∧ tcpReading.down (.unit asked octets) d
  refused : ∀ nm pair tx more lost r why, .unsentSeg nm pair tx more r lost ∈ project tcpLog →
    IpRefusal.below (Message := fictionet_interface_datagrams.IcmpMessage) r = .sendError why → OfLink why →
    ∃ hop bytes, IpRefused c ipLog why pair hop ∧ LinkRefused l linkLog why hop bytes
  /-- IP with an MTU that RFC 791 3.2 allows. -/
  large : 68 ≤ c.mtu.val → ∀ e ∈ project tcpLog, ∀ pair tx, TooLarge pair tx e → (∃ a, pair.remoteSocket.address = .v4 a) →
    48 < tx.bytes.length ∨ ∃ hop, IpRefused c ipLog .tooLarge pair hop ∧
      LinkRefused l linkLog .tooLarge hop (20 + tx.bytes.length)

section

variable {c : fictionet_layer_ip.Config} {l : _root_.Link.Calls.Config} {tcpLog tcpLog' : List TcpSettleEv}
  {tcp tcp' : List LayerEvSettle} {ipLog ipLog' : List IpNativeRoutedEv} {linkLog linkLog' : List LinkConfigEv}

/-- Steps of the other layers alone. -/
theorem SegmentsPlaced.of_none : SegmentsPlaced c l [] tcp ipLog linkLog :=
  ⟨fun _ here => (List.not_mem_nil here).elim, fun _ _ _ _ _ _ _ here => (List.not_mem_nil here).elim,
    fun _ _ here => (List.not_mem_nil here).elim⟩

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
  large least e here pair tx refused four := by
    rw [TcpLayerTopJoin.project_append] at here
    rcases List.mem_append.mp here with here | here
    · exact (first.large least e here pair tx refused four).imp_right fun ⟨hop, ip, link⟩ =>
        ⟨hop, ip.mono (List.subset_append_left ..), link.mono (List.subset_append_left ..)⟩
    · exact (next.large least e here pair tx refused four).imp_right fun ⟨hop, ip, link⟩ =>
        ⟨hop, ip.mono (List.subset_append_right ..), link.mono (List.subset_append_right ..)⟩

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
      obtain ⟨⟨-, -, -, ⟨_, rfl, -⟩ | ⟨_, rfl, -⟩⟩, -⟩ := step <;> rfl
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
      obtain ⟨⟨_, _, owed, -⟩, -⟩ := step
      have notice := notices u (by rw [owed]; simp)
      cases u <;> first | rfl | exact notice.elim
    | _ => rfl
  | _ => rfl

private theorem zip_flatMap {α β γ : Type} {f : α → List β} {g : α → List γ} (l : List α)
    (same : ∀ e ∈ l, (f e).length = (g e).length) :
    (l.flatMap f).zip (l.flatMap g) = l.flatMap fun e => (f e).zip (g e) := by
  induction l with
  | nil => rfl
  | cons e es ih =>
    simp only [List.flatMap_cons, List.zip_append (same e List.mem_cons_self),
      ih fun e' later => same e' (List.mem_cons_of_mem _ later)]

private theorem forall₂_filterMap {α β γ : Type} {R : α → β → Prop} {f : α → Option γ} {g : β → Option γ}
    (same : ∀ x y, R x y → f x = g y) {xs : List α} {ys : List β} (read : List.Forall₂ R xs ys) :
    xs.filterMap f = ys.filterMap g := by
  induction read with
  | nil => rfl
  | cons one _ ih => rw [List.filterMap_cons, List.filterMap_cons, same _ _ one, ih]

/-- **What IP asked of Link and had refused** is on Link's record, for the same hop, size and reason. -/
private theorem link_side {c : fictionet_layer_ip.Config} {l : _root_.Link.Calls.Config} {ipLog : List IpNativeRoutedEv}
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
          | never => rfl) (fun _ => rfl) fun _ => ⟨rfl, rfl, rfl⟩]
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
theorem SegmentsPlaced.of_step {Ab Rq Ur Q A : Type} {c : fictionet_layer_ip.Config} {l : _root_.Link.Calls.Config} {tcpLog : List TcpSettleEv}
    {ipLog : List IpNativeRoutedEv} {linkLog : List LinkConfigEv} {tcp doneTcp : List LayerEvSettle} {ip doneIp : List (Calls.Ev ..)}
    {link doneLink : List (Calls.Ev ..)} {udp : List (Calls.Ev _ Ab Rq Ur _ _ Q A _)} {H : List (Calls.Ev ..)} {num : layer.Routed _} {n₁ n₂ : U8}
    {ci : _ → Bool} {ai : _ → Bool}
    (tcpBelow : (project tcpLog).flatMap CallsEv.below = tookBelow TcpLayerTopJoin.tcpReadingWithSettle doneTcp tcp)
    (tcpDown : List.Forall₂ tcpReading.down (downs tcp) ((project tcpLog).flatMap CallsEv.down))
    (ipSteps : ∀ e ∈ ipLog, ∃ st st', (68 ≤ c.mtu.val → AtLeast68 st.q.pmtu4) ∧ IpNativeRoutedStep c st e st')
    (linkSteps : ∀ e ∈ linkLog, ∃ cs cs', (∀ u ∈ cs.state.nd.owedUp, LinkMtu.Notice u) ∧ LinkConfigStep l cs e cs')
    (ipBelow : ipLog.flatMap (ipNativeRoutedBelow c) = tookBelow RfcFormIpReading.ipReading doneIp ip)
    (ipAbove : ipLog.flatMap (ipNativeRoutedAbove c) = tookAbove RfcFormIpReading.ipReading doneIp ip)
    (ipUp : List.Forall₂ RfcFormIpReading.ipReading.up (ups ip) (ipLog.flatMap (ipNativeRoutedUp c)))
    (ipDown : List.Forall₂ RfcFormIpReading.ipReading.down (downs ip) (ipLog.flatMap (ipNativeRoutedDown c)))
    (linkAbove : linkLog.flatMap (linkConfigRfc l).above = tookAbove _root_.Link.Calls.linkReading doneLink link)
    (linkUp : List.Forall₂ _root_.Link.Calls.linkReading.up (ups link) (linkLog.flatMap (linkConfigRfc l).up))
    (lower : LinkedRecords link ip) (upper : LinkedRecords (unlesson ci ai ip) H) (merged : Merge num n₁ n₂ H tcp udp)
    (answered : ∀ asked, .down (.request asked) ∈ tcp → ∃ why, .unsent why ∈ tcp)
    (one : NoUnitAbove ip ∨ (downs H).length ≤ 1) : SegmentsPlaced c l tcpLog tcp ipLog linkLog := by
  have handed {x} (crossed : x ∈ downs tcp) : (x.lift layer.PairRefusal.Refused).asked ∈ aboves ip := by
    have there := List.mem_map_of_mem (f := Item.asked) (merged.downs_first.subset (List.mem_map_of_mem crossed))
    rw [← upper.down, aboves_unlesson] at there
    exact List.mem_of_mem_filter there
  have item {e d} (here : e ∈ project tcpLog) (down : d ∈ e.down) :
      ∃ x ∈ downs tcp, tcpReading.down x d ∧ (downs H).length ≤ 1 := by
    obtain ⟨x, crossed, read⟩ := LinkMtu.forall₂_mem_left tcpDown.flip (List.mem_flatMap.mpr ⟨e, here, down⟩)
    refine ⟨x, crossed, read, one.resolve_left fun none_ => ?_⟩
    cases x with
    | unit => exact none_.1 _ _ (mem_aboves.mp (handed crossed))
    | request => exact none_.2 _ (mem_aboves.mp (handed crossed))
    | refusal => cases d <;> exact read.elim
  have ipSteps' : ∀ e ∈ ipLog, ∃ st st', IpNativeRoutedStep c st e st' := fun e here =>
    let ⟨st, st', _, step⟩ := ipSteps e here; ⟨st, st', step⟩
  -- What IP has on record of a segment that TCP has as refused.
  have refusal {e d} {b : HostCalls.CallsBelow _} (here : e ∈ project tcpLog) (down : d ∈ e.down) (told : b ∈ e.below)
      (error : (∃ why, b = .sendError why) ∨ ∃ limit, b = .sizeRefusal limit) :
      ∃ x, tcpReading.down x d ∧ ∃ f, b = (tcpRefusalOf f).below ∧ ∃ e' ∈ ipLog,
        .refused (RfcFormIpReading.ipSendRefusalOf f) ∈ ipNativeRoutedUp c e' ∧
        (∀ req, .request req ∈ ipNativeRoutedAbove c e' → ∃ rq, x = .request rq ∧ req = RfcFormIpReading.ipRequestOf rq) ∧
        ∀ req, .send req ∈ ipNativeRoutedAbove c e' → ∃ rq octets, x = .unit rq octets ∧
          req = RfcFormIpReading.ipSendOf rq (RfcFormIpReading.ipWire octets) := by
    obtain ⟨x, crossed, read, most⟩ := item here down
    have took : b ∈ (project tcpLog).flatMap CallsEv.below := List.mem_flatMap.mpr ⟨_, here, told⟩
    rw [tcpBelow] at took
    obtain ⟨f, among, is⟩ : ∃ f, .unsent f ∈ tcp ∧ b = (tcpRefusalOf f).below := by
      rcases mem_tookBelow took with ⟨x, came_, _, is⟩ | ⟨_, no | no | no⟩
      · cases x with
        | never f => exact ⟨f, mem_came_never.mp came_, is⟩
        | record r => rcases error with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rcases r with (_ | _) | _ <;> cases is
      all_goals subst no; rcases error with ⟨_, no⟩ | ⟨_, no⟩ <;> cases no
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
    have same := merged.downs_first.subset (List.mem_map_of_mem crossed)
    have lone {w} (there : w ∈ aboves (unlesson ci ai ip)) : (x.lift layer.PairRefusal.Refused).asked = w := by
      rw [upper.down] at there
      obtain ⟨i, among, rfl⟩ := List.mem_map.mp there
      obtain ⟨j, is⟩ := List.length_eq_one_iff.mp (Nat.le_antisymm most (List.length_pos_of_mem among))
      rw [is, List.mem_singleton] at same among
      exact congrArg Item.asked (same.trans among.symm)
    have given {a} (above : a ∈ ipNativeRoutedAbove c e') : a ∈ tookAbove RfcFormIpReading.ipReading doneIp ip :=
      ipAbove ▸ List.mem_flatMap.mpr ⟨e', ran, above⟩
    refine ⟨x, read, f, is, e', ran, up, fun req above => ?_, fun req above => ?_⟩
    all_goals
      obtain ⟨w, there, _, is⟩ := (mem_tookAbove (given above)).resolve_right nofun
      cases w with
      | request rq =>
        cases is <;> have := lone (by rw [aboves_unlesson]; exact List.mem_filter.mpr ⟨there, rfl⟩) <;>
          cases x <;> cases this <;> exact ⟨_, rfl, rfl⟩
      | unit rq octets =>
        cases is <;> have := lone (by rw [aboves_unlesson]; exact List.mem_filter.mpr ⟨there, rfl⟩) <;>
          cases x <;> cases this <;> exact ⟨_, _, rfl, rfl⟩
      | refusal why => rcases why with ((_ | _) | _) | _ <;> cases is
      | call q => cases q <;> (try rename_i a; cases a) <;> cases is
  constructor
  · intro e here d down
    obtain ⟨x, crossed, read, most⟩ := item here down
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
      have less := merged.downs_first.length_le
      rw [← tcpDown.length_eq] at two
      rw [List.length_map] at less
      omega
  · intro nm pair tx more lost r why here reads own
    obtain ⟨x, read, f, is, e, ran, up, request, -⟩ :=
      refusal here (List.mem_singleton_self _) (List.mem_singleton_self _) (.inl ⟨_, reads⟩)
    obtain rfl : RfcFormIpReading.ipSendRefusalOf f = why := by rw [reads] at is; cases f <;> cases is <;> rfl
    obtain ⟨_, _, -, step⟩ := ipSteps e ran
    obtain ⟨req, hop, bytes, tos, above, down, below⟩ := step.link_refused own up
    obtain ⟨rq, rfl, rfl⟩ := request req (above ▸ List.mem_singleton_self _)
    exact ⟨hop, bytes, ⟨e, ran, rq, bytes, tos, above ▸ List.mem_singleton_self _, read.2.2.1, read.1, read.2.1,
      down ▸ List.mem_singleton_self _, up⟩, link_side lower ipSteps' linkSteps ipBelow ipDown linkAbove linkUp ran down below⟩
  · intro least e here pair tx large ⟨a, four⟩
    obtain ⟨more, down, b, told, error⟩ : ∃ more, .conn pair.localSocket.address pair.remoteSocket.address
        (.segment tx.bytes tx.ect tx.dontFragment more) ∈ e.down ∧
        ∃ b ∈ e.below, b = .sendError .tooLarge ∨ ∃ limit, b = .sizeRefusal limit := by
      rcases large with ⟨_, more, limit, _, rfl⟩ | ⟨_, more, _, rfl⟩ | ⟨_, _, limit, more, _, rfl⟩
      · exact ⟨more, .head _, _, .head _, .inr ⟨limit, rfl⟩⟩
      · exact ⟨more, .head _, _, .head _, .inl rfl⟩
      · exact ⟨more, .head _, _, .head _, .inr ⟨limit, rfl⟩⟩
    obtain ⟨x, read, f, is, e, ran, up, request, send⟩ := refusal here down told (error.imp_left fun is => ⟨_, is⟩)
    obtain ⟨limit, rfl⟩ : ∃ limit, f = .TooLarge limit := by
      rcases error with rfl | ⟨_, rfl⟩ <;> cases f <;> cases is
      exact ⟨_, rfl⟩
    have v4 {rq : fictionet_interface_datagrams.IpSend U32 Unit} (to : tcpToAddr rq.destination = pair.remoteSocket.address) :
        (RfcFormIpReading.ipRequestOf rq).ipv6 = false := by
      unfold RfcFormIpReading.ipRequestOf
      cases is : rq.destination with
      | V4 => rfl
      | V6 => rw [is, four] at to; cases to
    obtain ⟨_, _, held, step⟩ := ipSteps e ran
    rcases step.too_large4 least (held least) up with
      ⟨req, above, long⟩ | ⟨req, above, long⟩ | ⟨req, hop, bytes, tos, above, down, below, size⟩
    · obtain ⟨rq, octets, rfl, rfl⟩ := send req (above ▸ List.mem_singleton_self _)
      have long : 48 < (RfcFormIpReading.ipWire octets).length := long (v4 read.2.1) rfl
      left
      rw [← read.2.2.2.2.2.2.2.2]
      simpa [RfcFormIpReading.ipWire, tcpOcts] using long
    · obtain ⟨rq, rfl, rfl⟩ := request req (above ▸ List.mem_singleton_self _)
      exact .inl ((long (v4 read.2.1) rfl).trans_eq read.2.2.2.2.2.2.2)
    · obtain ⟨rq, rfl, rfl⟩ := request req (above ▸ List.mem_singleton_self _)
      obtain rfl : bytes = 20 + tx.bytes.length := (size (v4 read.2.1) rfl).trans (congrArg (20 + ·) read.2.2.2.2.2.2.2)
      exact .inr ⟨hop, ⟨e, ran, rq, _, tos, above ▸ List.mem_singleton_self _, read.2.2.1, read.1, read.2.1,
        down ▸ List.mem_singleton_self _, up⟩, link_side lower ipSteps' linkSteps ipBelow ipDown linkAbove linkUp ran down below⟩

end StackGlue.Poll
