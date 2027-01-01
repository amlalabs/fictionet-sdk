import StackProofs.Top.Accept.UdpItemsOnce
import StackProofs.Top.Glue.PollPublicSlowSyncLogged
import StackProofs.Top.Glue.TransportProtocolNumbers

/-! # The items of UDP's log, from the model's account of what crossed

`PublicUdpCrossing old log crossed` says what passed the sides of UDP while it logged `log`, after the datagrams
`old` were accepted. The log then has its items: the ones that passed are `crossed`, and each one outside the
ordinary run is one that may pass (`MayPass`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open UdpLayerSim UdpLayerTop UdpLayerRfc

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

/-- The SEND asked of IP for an accepted datagram, in the text's words. -/
theorem _root_.StackGlue.Poll.PublicUdpSend.Asked.asksIp {send : PublicUdpSend}
    {request : fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading} (asked : send.Asked request) :
    AsksIp (datagramOf send) request := by
  have permitted : request.initializing = (datagramOf send).permitted := by
    have := asked.permitted
    unfold datagramOf
    cases checked : send.check <;> cases acquires : request.initializing <;> simp_all
  have zero : (toAddress request.source).zero = (datagramOf send).permitted := by
    rw [← permitted]
    cases acquires : request.initializing with
    | true => rw [(asked.acquiring acquires).1]; exact coldWildcardZeroAddr_zero .v4
    | false => exact asked.nonzero acquires
  exact {
    destination := asked.destination, source := asked.source, permitted, zero
    protocol := asked.protocol.trans udp_protocol_number, tos := asked.tos, hop := asked.hop, df := asked.df
    count := by rw [asked.options]; exact send.options_length.symm
    long := by
      have parts : send.options.length + send.data.length = send.payload.length := by
        rw [← List.length_append]; exact congrArg _ (List.take_append_drop ..)
      exact asked.payload.trans (by change _ = send.options.length + 8 + send.data.length; omega)
    noLimit := asked.receiver }

/-- The text's `ends` marks the items the model reads an end from. -/
theorem ends_eq (item : UdpEv) : ends item = (PublicUdpHistoryItem.finish item).isSome := by
  have report : ∀ r : Ab, ends (.up (.record r)) = (udpReportFinish r).isSome ∧
      ends (.up (.answer (.inl (.inr (.pulled (.Up r)))))) = (udpReportFinish r).isSome := by
    intro r
    cases r with
    | IpResult row result => cases row <;> cases result <;> exact ⟨rfl, rfl⟩
    | _ => exact ⟨rfl, rfl⟩
  cases item with
  | down item => cases item <;> rfl
  | up told =>
    cases told with
    | record r => exact (report r).1
    | never _ => rfl
    | answer answer =>
      rcases answer with (_ | pull) | _
      · rfl
      · rcases pull with pulled | _
        · cases pulled with
          | Up r => exact (report r).2
          | _ => rfl
        · rfl
      · rfl
  | _ => rfl

/-- Each item outside the ordinary run may pass, after the datagrams `old` and those accepted before it. -/
def ApartMayPass (old : List Datagram) (items : List UdpItem) : Prop :=
  ∀ before item after, items = before ++ .apart item :: after → MayPass (old ++ acceptedIn before) item

theorem ApartMayPass.snoc {old : List Datagram} {items : List UdpItem} (earlier : ApartMayPass old items) (x : UdpItem)
    (last : ∀ item, x = .apart item → MayPass (old ++ acceptedIn items) item) : ApartMayPass old (items ++ [x]) := by
  intro before item after split
  rcases List.eq_nil_or_concat after with rfl | ⟨rest, y, rfl⟩
  · obtain ⟨rfl, same_⟩ := List.append_inj' split rfl
    exact last item (List.singleton_inj.mp same_)
  · rw [List.concat_eq_append, ← List.cons_append, ← List.append_assoc] at split
    exact earlier before item rest (List.append_inj' split rfl).1

/-- Every log that crossed has its items. -/
theorem UdpItemsOf.of_crossing {old : List PublicUdpSend} {log : PublicUdpLog} {crossed : List PublicUdpHistoryItem}
    (crossing : PublicUdpCrossing old log crossed) :
    ∃ items, UdpItemsOf log items ∧ passedIn items = crossed ∧ ApartMayPass (old.map datagramOf) items := by
  induction crossing with
  | nil => exact ⟨[], .nil, rfl, fun _ _ _ no => by simp at no⟩
  | model item _ _ ih =>
    obtain ⟨items, before, rfl, apart⟩ := ih
    exact ⟨_, before.model item, by simp [passedIn], apart.snoc _ fun _ no => nomatch no⟩
  | wrote reads asks length _ ih =>
    obtain ⟨items, before, rfl, apart⟩ := ih
    exact ⟨_, before.wrote reads asks length, by simp [passedIn],
      apart.snoc _ fun _ is_ => by cases is_; exact .inl rfl⟩
  | refused selects reads asks sent _ ih =>
    obtain ⟨items, before, rfl, apart⟩ := ih
    obtain ⟨send, earlier, asked⟩ := sent
    refine ⟨_, before.refused selects reads asks, by simp [passedIn], ?_⟩
    rw [← List.singleton_append, ← List.append_assoc]
    refine (apart.snoc _ fun _ is_ => ?_).snoc _ fun _ is_ => by cases is_; exact .inr trivial
    cases is_
    exact .inr ⟨_, by rw [before.accepted_eq, ← List.map_append]; exact List.mem_map_of_mem earlier, asked.asksIp⟩
  | later _ ih =>
    obtain ⟨items, before, rfl, apart⟩ := ih
    exact ⟨_, before.later, by simp [passedIn], apart.snoc _ fun _ is_ => by cases is_; exact .inr trivial⟩
  | waits _ ih =>
    obtain ⟨items, before, rfl, apart⟩ := ih
    exact ⟨_, before.waits, by simp [passedIn], apart.snoc _ fun _ is_ => by cases is_; exact .inr trivial⟩
  | expired reads _ ih =>
    obtain ⟨items, before, rfl, apart⟩ := ih
    exact ⟨_, before.expired reads, rfl, apart⟩
  | passedUp reads finishes _ ih =>
    obtain ⟨items, before, rfl, apart⟩ := ih
    exact ⟨_, before.passedUp reads, by simp [passedIn],
      apart.snoc _ fun _ is_ => by cases is_; exact .inl ((ends_eq _).trans finishes)⟩
  | @inside _ _ event quiet _ ih =>
    obtain ⟨items, before, rfl, apart⟩ := ih
    cases event with
    | send sent => exact ⟨_, before.accepted sent, by simp [passedIn], apart.snoc _ fun _ no => nomatch no⟩
    | model _ => exact quiet.elim
    | source e =>
      refine ⟨_, before.quiet (event := .source e) ?_, rfl, apart⟩
      cases e <;> first | exact quiet.elim | exact quiet
    | lookup e =>
      refine ⟨_, before.quiet (event := .lookup e) ?_, rfl, apart⟩
      cases e <;> first | exact quiet.elim | trivial

/-- What passed in the items of a log is what the model says crossed. -/
theorem UdpItemsOf.crossed_eq {old : List PublicUdpSend} {log : PublicUdpLog} {items : List UdpItem}
    {crossed : List PublicUdpHistoryItem} (reads : UdpItemsOf log items)
    (crossing : PublicUdpCrossing old log crossed) : passedIn items = crossed := by
  obtain ⟨_, here, passed, -⟩ := of_crossing crossing
  rw [reads.unique here]; exact passed

/-- A log in which UDP took no datagram and nothing passed its sides has no items. -/
theorem _root_.StackGlue.Poll.UdpSilentLog.items {log : PublicUdpLog} (silent : UdpSilentLog log) : UdpItemsOf log [] := by
  obtain ⟨items, read, passed, -⟩ := UdpItemsOf.of_crossing (silent.crossed [])
  have accepted := read.accepted_eq
  rw [silent.sends] at accepted
  cases items with
  | nil => exact read
  | cons item _ => cases item <;> simp [passedIn, acceptedIn] at passed accepted

/-- Each item of a log outside the ordinary run may pass. -/
theorem UdpItemsOf.apart {old : List PublicUdpSend} {log : PublicUdpLog} {items : List UdpItem}
    {crossed : List PublicUdpHistoryItem} (reads : UdpItemsOf log items)
    (crossing : PublicUdpCrossing old log crossed) : ApartMayPass (old.map datagramOf) items := by
  obtain ⟨_, here, -, apart⟩ := of_crossing crossing
  rw [reads.unique here]; exact apart

#print axioms UdpItemsOf.crossed_eq
#print axioms UdpItemsOf.apart

end StackAccept
