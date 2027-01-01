import LinkLayer.Lemmas.Nd.Places
import LinkLayer.Inv.State.CleanAt
import LinkLayer.Inv.State.Invariant
import LinkLayer.Inv.State.Memory
import LinkLayer.Inv.State.Ring
import LinkLayer.Lemmas.PlainFrame
import LinkLayer.Lemmas.Nd.Bridge.Base.CleanAt
import LinkLayer.Lemmas.Progress.NsDue

/-! # Results of the bridge specs that `TopDeps` names

The result structures of `request_top_spec`, `confirm6_top_spec`,
`resolve6_top_spec` and `arrive_dispatch_top_spec`. They sit below both those
specs and `LinkLayerTop.TopDeps`, which states the same results. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerNdCore

set_option autoImplicit false

namespace LinkLayerNdBridge

variable {lm : _root_.Link.Calls.LinkMemory}

/-- What `request_top_spec` gives about `s'`, `es`, `q'`. -/
structure RequestTopSpecPost (c : _root_.Link.Calls.Config) (s : lm.State) (q : _root_.Link.Calls.State) (rq : fictionet_interface_packets.AddressRequest) (s' : lm.State) (es : List _root_.Link.Calls.Ev) (q' : _root_.Link.Calls.State) : Prop where
  run : discovery.Link.request lm.mem s s.now rq = ok s'
  runs : Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es q'
  below_nil : es.flatMap (_root_.Link.Calls.rfc c).below = []
  above_eq : es.flatMap (_root_.Link.Calls.rfc c).above = [.request (readAddressRequest rq)]
  up_eq : es.flatMap (_root_.Link.Calls.rfc c).up = [.answerDone]
  down_nil : es.flatMap (_root_.Link.Calls.rfc c).down = []
  time_ok : (∀ e ∈ es, (_root_.Link.Calls.rfc c).time e = none ∨
      (_root_.Link.Calls.rfc c).time e = some s.now.val)
  inv : StateInv c s' q'
  clean : (CleanAt c s q s.now.val → CleanAt c s' q' s.now.val)

/-- What `confirm6_top_spec` gives about `s'`, `es`, `q'`. -/
structure Confirm6TopSpecPost (c : _root_.Link.Calls.Config) (s : lm.State) (q : _root_.Link.Calls.State) (cf : fictionet_interface_packets.Confirm) (s' : lm.State) (es : List _root_.Link.Calls.Ev) (q' : _root_.Link.Calls.State) : Prop where
  run : discovery.Link.confirm6 lm.mem s s.now cf = ok s'
  runs : Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es q'
  below_nil : es.flatMap (_root_.Link.Calls.rfc c).below = []
  above_eq : es.flatMap (_root_.Link.Calls.rfc c).above = [.confirm (readConfirm cf)]
  up_eq : es.flatMap (_root_.Link.Calls.rfc c).up = [.answerDone]
  down_nil : es.flatMap (_root_.Link.Calls.rfc c).down = []
  time_ok : (∀ e ∈ es, (_root_.Link.Calls.rfc c).time e = none ∨
      (_root_.Link.Calls.rfc c).time e = some s.now.val)
  inv : StateInv c s' q'
  clean : (CleanAt c s q s.now.val → CleanAt c s' q' s.now.val)

/-- What `resolve6_top_spec` gives about `s'`, `es`, `q'`. -/
structure Resolve6TopSpecPost (c : _root_.Link.Calls.Config) (s : lm.State) (q : _root_.Link.Calls.State) (addr : U128) (s' : lm.State) (es : List _root_.Link.Calls.Ev) (q' : _root_.Link.Calls.State) : Prop where
  run : discovery.Link.resolve6 lm.mem s s.now addr = ok s'
  runs : Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es q'
  below_nil : es.flatMap (_root_.Link.Calls.rfc c).below = []
  above_nil : es.flatMap (_root_.Link.Calls.rfc c).above = []
  up_nil : es.flatMap (_root_.Link.Calls.rfc c).up = []
  down_nil : es.flatMap (_root_.Link.Calls.rfc c).down = []
  time_ok : (∀ e ∈ es, (_root_.Link.Calls.rfc c).time e = none ∨
      (_root_.Link.Calls.rfc c).time e = some s.now.val)
  inv : StateInv c s' q'
  clean : (CleanAt c s q s.now.val → CleanAt c s' q' s.now.val)
  now_eq : s'.now = s.now
  waiting : ∀ (a : Std.Array U8 16#usize), addr = core.num.U128.from_be_bytes a →
      (Link.destination lm.mem s (.V6 a) = ok none ∧
        addr ≠ 0#u128 ∧ addr ≠ 1#u128 ∧ addr.val / 2 ^ 120 ≠ 0xff ∧
        (∃ src, nd.Nd.assigned_source lm.mem s.nd = ok src ∧
          (src ≠ 0#u128 ∨ nd.Nd.has_tentative lm.mem s.nd = ok true))) →
      Machines.Calls.Busy lm.takes s' s'.now ∧
      ∀ s'', lm.layer.prepare s' s'.now = ok (none, s'') →
        ∃ w, lm.layer.wake s'' = ok w ∧ w.val ≠ U64.max

/-- The ARP record on the very state and log chosen by a receive. The table is read
after expiry removes entries that are no longer fresh at the new clock. -/
structure ArriveArpRecord (c : _root_.Link.Calls.Config)
    (s : lm.State) (q : _root_.Link.Calls.State) (s' : lm.State) (q' : _root_.Link.Calls.State) : Prop where
  table : (∀ entry ∈ q.arp.table, ArpEntryHasRow s entry) → s'.now.val < U64.max →
    ∀ entry ∈ q'.arp.table, q'.arp.clock < entry.2.merged + c.station.timeout → ArpEntryHasRow s' entry
  requests : ArpRequestsRecorded s q → ArpRequestsRecorded s' q'

theorem ArriveArpRecord.of_rows {c : _root_.Link.Calls.Config}
    {s s' : lm.State} {q q' : _root_.Link.Calls.State}
    (prior : StateInv c s q) (returned : StateInv c s' q')
    (rows : s'.neighbours = s.neighbours) (table : q'.arp.table.Sublist q.arp.table)
    (asked : q.arp.asked ⊆ q'.arp.asked) : ArriveArpRecord c s q s' q' := by
  constructor
  · intro held within entry member fresh
    have someRow := prior.arp_entry_held_at (table.subset member) (held entry (table.subset member))
      (now := s'.now) (by rwa [← prior.station_timeout, ← returned.clock_eq]) within
    simpa only [ArpEntryHasRow, rows] using someRow
  · intro requests row member at_ stamp
    exact asked (requests.same (congrArg (·.val) rows) row member at_ stamp)

/-- What `arrive_dispatch_top_spec` gives about `a`, `s'`, `es`, `q'`. -/
structure ArriveDispatchTopSpecPost (c : _root_.Link.Calls.Config) (s : lm.State) (q : _root_.Link.Calls.State) (now : U64) (below : fictionet_interface_frames.Wire (Slice U8)) (a : fictionet_core.layer.Arrival (fictionet_interface_packets.ToIp (Aeneas.Std.Slice Aeneas.Std.U8)) fictionet_interface_frames.Device) (s' : lm.State) (es : List _root_.Link.Calls.Ev) (q' : _root_.Link.Calls.State) : Prop where
  run : lm.takes.arrive s now below = ok (a, s')
  cases : (a = .Done ∨ ∃ x, a = .Up x)
  runs : Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es q'
  above_nil : es.flatMap (_root_.Link.Calls.rfc c).above = []
  down_nil : es.flatMap (_root_.Link.Calls.rfc c).down = []
  time_ok : (∀ e ∈ es, (_root_.Link.Calls.rfc c).time e = none ∨
      (_root_.Link.Calls.rfc c).time e = some (max s.now.val (min now.val (U64.max - 1))))
  inv : StateInv c s' q'
  places : PlacesForHeard (AbsentAfter c q) es := by exact .inl (by simp [KeepsPlaces])
  arp_record : ArriveArpRecord c s q s' q'
  now_eq : s'.now.val = max s.now.val (min now.val (U64.max - 1))
  clean : LinkLayerTop.SettledAt c s q (max s.now.val (min now.val (U64.max - 1))) →
    LinkLayerTop.SettledAt c s' q' (max s.now.val (min now.val (U64.max - 1)))
  puts : LinkLayerProgress.PutsOff s'.now.val q.nd es
  below_eq : ((es.flatMap (_root_.Link.Calls.rfc c).below = [.frame (below.bytes.val.map _root_.Link.ofWire)] ∧
       es.flatMap (_root_.Link.Calls.rfc c).up = (match (generalizing := false) a with | .Up x => [readToIp x] | _ => [])) ∨
      (a = .Done ∧ (Machines.Calls.OwesPrepare lm.takes s now ∨ Machines.Calls.HeldBack lm.takes s now) ∧
       s'.owed_len.val = 8 ∧ q'.Asks (.frame (below.bytes.val.map _root_.Link.ofWire)) ∧
       (_root_.Link.Calls.rfc c).controlOnly [] (.frame (below.bytes.val.map _root_.Link.ofWire)) ∧
       es.flatMap (_root_.Link.Calls.rfc c).below = [] ∧
       es.flatMap (_root_.Link.Calls.rfc c).up = []))
  /-- The frame has a type field, or no ARP and no IPv4 packet was taken from it. -/
  typed : (∃ f kind data, _root_.Link.Eth.Receives (below.bytes.val.map _root_.Link.ofWire) (.ok f) ∧
      f.payload = .typed kind data) ∨ ∀ e ∈ es, LinkLayerArp.PlainFrame e := by exact .inr (by simp [LinkLayerArp.PlainFrame])

/-- What the arrival takes came under its EtherType. -/
theorem ArriveDispatchTopSpecPost.plainFrame {c : _root_.Link.Calls.Config} {s s' : lm.State}
    {q q' : _root_.Link.Calls.State} {now : U64} {below : fictionet_interface_frames.Wire (Slice U8)}
    {a : fictionet_core.layer.Arrival (fictionet_interface_packets.ToIp (Slice U8)) fictionet_interface_frames.Device}
    {es : List _root_.Link.Calls.Ev} (post : ArriveDispatchTopSpecPost c s q now below a s' es q') :
    ∀ e ∈ es, LinkLayerArp.PlainFrame e := by
  rcases post.typed with ⟨_, _, _, receives, typed⟩ | typed
  · refine LinkLayerArp.plainFrame_of_frame receives typed post.runs (fun x took => ?_) post.down_nil
    rcases post.below_eq with ⟨one, _⟩ | ⟨_, _, _, _, _, none_, _⟩
    · rw [one] at took; exact List.mem_singleton.mp took
    · rw [none_] at took; exact absurd took List.not_mem_nil
  · exact typed

end LinkLayerNdBridge
