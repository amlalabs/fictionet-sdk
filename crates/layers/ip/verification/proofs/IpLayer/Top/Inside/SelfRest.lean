import IpLayer.Lemmas.Queue.SameWay
import IpLayer.Top.Inside.Answered
import IpLayer.Top.RoutesRest
import IpLayer.Top.Runs.GroupHop4
import IpLayer.Top.Runs.OwnHops

/-! # What is for the host itself stays so until a route ends, and is for no loopback address and no group -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerSend IpLayerV4 IpLayerV6
open FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole

set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {c₀ : Config} {h : Hosted} {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {st : IpEvolvedState} {u : U64}

/-- The host has the same addresses for its own at two times when the same routes are over. -/
theorem IpEvolvedState.toSelf_same (st : IpEvolvedState) {t u : U64}
    (same4 : ∀ route ∈ st.tried4, t.val < route.expires_at.val ↔ u.val < route.expires_at.val)
    (same6 : ∀ route ∈ st.tried6, t.val < route.expires_at.val ↔ u.val < route.expires_at.val) (address : List UInt8) :
    st.ToSelf c₀ t.val address ↔ st.ToSelf c₀ u.val address := by
  have at_ (now : U64) (P : U64 → Prop) : (∃ at_ : U64, at_.val = now.val ∧ P at_) ↔ P now :=
    ⟨fun ⟨_, is, holds⟩ => UScalar.eq_of_val_eq is ▸ holds, (⟨now, rfl, ·⟩)⟩
  unfold IpEvolvedState.ToSelf IpEvolvedState.takes4 IpEvolvedState.takes6
  simp only [at_, selectRoute4_same same4, selectRoute6_same same6]

/-- An address that is the host's at `u` is the host's already at IP's clock, when no route ends between them. -/
theorem RoutedAt.self_rest (at_ : RoutedAt mem c₀ h s st) (laws : MemLaws mem) (rest : RoutesRest mem s u)
    (later : s.host.now.val ≤ u.val) {address : List UInt8} (self : st.ToSelf c₀ u.val address) :
    st.ToSelf c₀ s.host.now.val address := by
  obtain ⟨view, reads⟩ := IpReads.exists laws s
  have same4 (own : U32) : st.takes4 u own = st.takes4 s.host.now own := by
    unfold IpEvolvedState.takes4
    rw [at_.routes4, ← (at_.inv.reads4 reads).2.2, rest.select_route4 reads le_rfl later]
  have same6 (own : U128) : st.takes6 u own = st.takes6 s.host.now own := by
    unfold IpEvolvedState.takes6
    rw [at_.routes6, ← (at_.inv.reads6 reads).2.2, rest.select_route6 reads le_rfl later]
  refine self.imp id (.imp id fun ⟨clock, when_, which⟩ => ⟨_, rfl, ?_⟩)
  obtain rfl := UScalar.eq_of_val_eq when_
  simpa only [same4, same6] using which

/-- A message that the host wrote to an address of its own goes to no loopback address: the host holds none and takes none in. -/
theorem RoutedAt.self_not_loopback (at_ : RoutedAt mem c₀ h s st) {f : StackBoundary.Frame} (own : HostMessage f.bytes) {t : Nat}
    (self : st.ToSelf c₀ t (frameKey f).destination) :
    ¬ (if (frameKey f).ipv6 then loopback6 (frameKey f).destination else loopback4 (frameKey f).destination) := by
  rcases own.version with ⟨long, version⟩ | ⟨long, version⟩
  · rw [frameKey4 version, key4_words long] at self ⊢
    simpa [loopback4_natBytes] using (at_.self_host4 self).notLoop
  · rw [frameKey6 long version, Whole.key6, IpLayerV6.destination6_eq _ long, ← wireDestination6_val] at self ⊢
    have single := at_.self_host6 self
    simp only [unicastSource6, Bool.and_eq_true, bne_iff_ne] at single
    simpa [loopback6_natBytes _ (u128_lt _)] using single.1.2

/-- A report of a group is never for the host itself: no group address is the host's own. -/
theorem RoutedAt.report_not_self (at_ : RoutedAt mem c₀ h s st) {call : MulticastCall} {f : StackBoundary.Frame}
    (report : ReportOf call f) {t : Nat} : ¬ st.ToSelf c₀ t (frameKey f).destination := by
  obtain ⟨reportable, addrs4, addrs6, rfl⟩ := report
  intro self
  obtain four | ⟨⟨long, version⟩, -⟩ := frameFrom_own call addrs4 addrs6
  · rw [frameKey4 four.version, key4_words four.long] at self
    have single := (at_.self_host4 self).low
    have group := (call.frameFrom_hop4 reportable four.version).1
    rw [wireDestination4_val] at single
    omega
  · rw [frameKey6 long version] at self
    cases call with
    | join4 | leave4 => simp [MulticastCall.frameFrom, MulticastCall.octetsFrom, IpLayerMulticast.igmpPacket_version] at version
    | join6 | leave6 =>
      simp only [Whole.key6, MulticastCall.frameFrom, MulticastCall.octetsFrom, mldPacket_destination] at self
      exact absurd (at_.self_host6 (d := ⟨FictionetSpec.Ip.mldAllMldv2Routers⟩) self) (by decide)

#print axioms RoutedAt.self_rest
#print axioms RoutedAt.self_not_loopback
#print axioms RoutedAt.report_not_self

/-- No frame owed that is for the host itself is for a loopback address. -/
theorem RoutedAt.owed_not_loopback (at_ : RoutedAt mem c₀ h s st) {f : StackBoundary.Frame} (owed : f ∈ st.q.owed) {t : Nat}
    (self : st.ToSelf c₀ t (frameKey f).destination) :
    ¬ (if (frameKey f).ipv6 then loopback6 (frameKey f).destination else loopback4 (frameKey f).destination) := by
  obtain ⟨held, holds, queue⟩ := at_.inv.owed
  obtain ⟨o, there, frame⟩ := List.mem_flatMap.mp (queue ▸ owed : f ∈ held.flatMap IpLayerQueue.OwedMessage.frames)
  have sound := holds.sound o there
  rw [sound.frame_key f frame] at self ⊢
  exact at_.self_not_loopback sound.own self

end IpLayerTop
