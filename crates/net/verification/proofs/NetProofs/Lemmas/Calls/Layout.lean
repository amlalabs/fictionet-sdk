import LinkLayer.Top.Constants
import NetProofs.Acceptance.NewMemory
import IpLayer.Top.ArenaParts
import StackProofs.Lemmas.SameVec
import StackProofs.Lemmas.SliceWalk
import StackProofs.Top.IpArenas
import StackProofs.Top.SocketLayout

/-! # `Limits::layout`: how long each arena of a network is, for every limit

The one place its body, and those of the sums it takes, are opened. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open NetAccept (NetLimits dataFor eachOf endBytesFor messageBytesFor messagesFor mostDatagrams neighboursFor noticesFor reassemblyFor
  sizesOf)
open SameVec (thenOk)
open SliceWalk (at_end at_next)
open StackTop (first_message_arena_answers message_arena_answers reassembly_arena_answers)
open StackTop.SocketLayout

set_option autoImplicit false

namespace NetCalls

/-- The data of the longest datagram is what IP asks room for. -/
theorem data_for_eq (limits : NetLimits) : dataFor limits = IpLayerTop.packetData limits.packet_bytes.val := by
  unfold dataFor IpLayerTop.packetData
  split <;> split <;> omega

/-- And the octets for the datagrams are those of IP's slots. -/
theorem reassembly_for_eq (limits : NetLimits) : reassemblyFor limits = IpLayerTop.slotsBytes (dataFor limits) := by
  unfold reassemblyFor IpLayerTop.slotsBytes dataFor
  omega

/-- There is one socket for each that the groups count. -/
theorem each_of_length {B : Type} (groups : Slice (Usize × B)) : (eachOf groups).length = countOf groups.val := by
  simp [eachOf, countOf, List.length_flatMap]

/-- The limits the layers take, with more places for neighbours than for default routers, packets of 68 octets and four
messages at least. -/
theorem taken_iff (limits : NetLimits) : NetAccept.Taken limits ↔
    Valid (sizesOf limits) ∧ fictionet_layer_link.nd.ROUTERS6.val < neighboursFor limits ∧
      68 ≤ limits.packet_bytes.val ∧ 4 ≤ limits.icmp_messages.val := by
  simp only [NetAccept.Taken, Valid, StackAccept.TcpMisfit, not_or, Nat.not_lt, and_assoc]

/-- Every number fits a `usize`. -/
theorem fits_iff (limits : NetLimits) :
    NetAccept.Fits limits ↔ Fits (sizesOf limits) ∧
      noticesFor limits ≤ Usize.max ∧ reassemblyFor limits ≤ Usize.max ∧ messageBytesFor limits ≤ Usize.max := by
  simp only [NetAccept.Fits, Fits, each_of_length, and_assoc]

/-- The octets of the messages are an even number, which `usize::MAX` is not. -/
private theorem message_bytes_even (limits : NetLimits) : messageBytesFor limits % 2 = 0 := by
  have even : 2 ∣ dataFor limits + 40 := by unfold dataFor; omega
  have := even.mul_left limits.icmp_messages.val
  unfold messageBytesFor endBytesFor; omega

theorem message_bytes_lt {limits : NetLimits} (fits : NetAccept.Fits limits) : messageBytesFor limits < Usize.max := by
  have fit := ((fits_iff limits).mp fits).2.2.2
  have even := message_bytes_even limits
  have odd : Usize.max % 2 = 1 := by rcases System.Platform.numBits_eq with bits | bits <;> simp [Usize.max, Usize.numBits, bits]
  omega

/-- `need` has the lengths of a network on `limits`. -/
def Lengths (limits : NetLimits) (need : fictionet_net.net.limits.Layout) : Prop :=
  need.sockets.tcp.val = (eachOf limits.tcp).length ∧ need.sockets.udp.val = (eachOf limits.udp).length ∧
    need.neighbors.val = neighboursFor limits ∧ need.link_notices.val = noticesFor limits ∧
    need.reassembly.val = reassemblyFor limits ∧ need.messages.val = messagesFor limits ∧
    need.message_bytes.val = messageBytesFor limits ∧ need.first_message_bytes.val = endBytesFor limits + 4 * 576

/-- What `layout` answers for `limits`. -/
def Laid (limits : NetLimits) :
    core.result.Result fictionet_net.net.limits.Layout sockets.layout.LayoutError → Prop
  | .Ok need => NetAccept.Taken limits ∧ NetAccept.Fits limits ∧ Lengths limits need
  | .Err .InvalidConfig => ¬ NetAccept.Taken limits
  | .Err .Overflow => ¬ NetAccept.Fits limits

/-- The sizes are the ones `build` hands on. -/
theorem sizes_run (limits : NetLimits) : fictionet_net.net.limits.Limits.config limits = ok (sizesOf limits) := by
  unfold fictionet_net.net.limits.Limits.config
  rfl

private theorem too_few_neighbours_answers (limits : NetLimits) :
    ∃ few, fictionet_net.net.limits.Limits.too_few_neighbors limits = ok few ∧
      (few = false ↔ fictionet_layer_link.nd.ROUTERS6.val < neighboursFor limits) := by
  have fewest : fictionet_net.net.limits.FEWEST_NEIGHBORS = ok 3#usize := by
    unfold fictionet_net.net.limits.FEWEST_NEIGHBORS
    obtain ⟨sum, run, value⟩ := Library.ok_of_spec (Usize.add_spec (x := fictionet_layer_link.nd.ROUTERS6) (y := 1#usize)
      (by rw [LinkConstants.routers6_val]; scalar_tac))
    exact run.trans (congrArg ok (UScalar.eq_of_val_eq (by simpa [LinkConstants.routers6_val] using value)))
  unfold fictionet_net.net.limits.Limits.too_few_neighbors neighboursFor
  rw [LinkConstants.routers6_val]
  cases limits.neighbors with
  | ForSockets => exact ⟨false, rfl, by simp⟩
  | Set count =>
    refine ⟨_, thenOk fewest rfl, ?_⟩
    simp only [decide_eq_false_iff_not]
    scalar_tac

/-- One of the sizes counts as all `count` that are alike. -/
private theorem most_of_group (count : Nat) (sizes : sockets.layout.UdpBuffers) (rest : Nat) :
    (List.replicate count sizes).foldr (fun sizes most => max sizes.datagrams.val most) rest =
      if 0 < count then max sizes.datagrams.val rest else rest := by
  induction count with
  | zero => rfl
  | succ count ih => rw [List.replicate_succ, List.foldr_cons, ih]; grind

/-- The loop of `most_datagrams`, with the groups `left` to read. -/
private theorem most_datagrams_answers {groups : Slice (Usize × sockets.layout.UdpBuffers)}
    {left : List (Usize × sockets.layout.UdpBuffers)} : ∀ {most i : Usize}, groups.val.drop i.val = left →
    ∃ answer, fictionet_net.net.limits.most_datagrams_loop groups most i = ok answer ∧
      answer.val = max most.val ((left.flatMap fun group => List.replicate group.1.val group.2).foldr
        (fun sizes most => max sizes.datagrams.val most) 0) := by
  induction left with
  | nil =>
    intro most i left
    exact ⟨most, by rw [fictionet_net.net.limits.most_datagrams_loop]; exact ite_eq_right (at_end left), by simp⟩
  | cons group rest ih =>
    intro most i left
    obtain ⟨more, read, next, step, left⟩ := at_next left
    obtain ⟨answer, run, is⟩ := ih (most := if group.1 > 0#usize then
      if most < group.2.datagrams then group.2.datagrams else most else most) left
    refine ⟨answer, ?_, by rw [is, List.flatMap_cons, List.foldr_append, most_of_group]; split <;> split <;> scalar_tac⟩
    rw [fictionet_net.net.limits.most_datagrams_loop, ite_eq_left more, read, bind_ok]
    exact thenOk (a := ⟨group.2.datagrams, group.2.bytes⟩) (by rw [sockets.layout.queue_sizes])
      (thenOk (by split <;> [split; skip] <;> rfl) (thenOk step run))

/-- The places for neighbours, or `none` past `usize`. -/
private theorem neighbour_places_answers (limits : NetLimits) {laid : sockets.layout.SocketLayout}
    (tcp : laid.tcp.val = (eachOf limits.tcp).length) (udp : laid.udp.val = (eachOf limits.udp).length) :
    ∃ places, fictionet_net.net.limits.Limits.neighbor_places limits laid = ok places ∧
      SumIs 0 (neighboursFor limits) places := by
  unfold fictionet_net.net.limits.Limits.neighbor_places neighboursFor
  cases limits.neighbors with
  | Set count => exact ⟨some count, rfl, (Nat.zero_add _).symm⟩
  | ForSockets =>
    obtain ⟨sum, run, value⟩ := add_spec laid.tcp laid.udp
    obtain ⟨most, mostRun, mostIs⟩ := most_datagrams_answers (groups := limits.udp) (most := 0#usize) (i := 0#usize) rfl
    replace mostIs : most.val = mostDatagrams limits.udp := by simpa [mostDatagrams, eachOf] using mostIs
    simp only [run, bind_ok, fictionet_net.net.limits.NEIGHBORS, fictionet_net.net.limits.most_datagrams, mostRun]
    rw [tcp, udp] at value
    cases sum <;> simp only [SumIs] at value ⊢
    · exact ⟨none, rfl, by simp only; omega⟩
    · split <;> split <;> refine ⟨_, rfl, ?_⟩ <;> simp only <;> scalar_tac

/-- The octets of IP's memory: they are `usize::MAX` exactly when a `usize` does not hold them, as neither of the
numbers here can be that one: divided by nine, and by two, they leave another remainder. -/
private theorem ip_octets_answers (limits : NetLimits) {messages : Usize} (places : messages.val = messagesFor limits) :
    ∃ reassembly bytes, reassembly_arena limits.packet_bytes = ok reassembly ∧
      message_arena limits.packet_bytes messages = ok bytes ∧
      if reassembly = core.num.Usize.MAX ∨ bytes = core.num.Usize.MAX then
        Usize.max < reassemblyFor limits ∨ Usize.max < messageBytesFor limits
      else reassembly.val = reassemblyFor limits ∧ bytes.val = messageBytesFor limits := by
  obtain ⟨reassembly, run, value⟩ := reassembly_arena_answers limits.packet_bytes
  obtain ⟨bytes, run', value'⟩ := message_arena_answers limits.packet_bytes messages
  refine ⟨reassembly, bytes, run, run', ?_⟩
  rw [← data_for_eq, ← reassembly_for_eq] at value
  replace value' : bytes.val = min (messageBytesFor limits) Usize.max := by rw [value', ← data_for_eq, places]; rfl
  have most (x : Usize) : x = core.num.Usize.MAX ↔ x.val = Usize.max := by scalar_tac
  have odd : Usize.max % 2 = 1 ∧ Usize.max % 9 ≠ 1 := by
    rcases System.Platform.numBits_eq with bits | bits <;> simp [Usize.max, Usize.numBits, bits]
  have ninth : reassemblyFor limits % 9 = 1 := by unfold reassemblyFor dataFor; omega
  have even := message_bytes_even limits
  simp only [most]
  split <;> omega

/-- **`layout` is exact, for every limit**: it refuses exactly the limits the layers do not take, too few places for
neighbours or messages and too short packets, answers `Overflow` exactly when a length does not fit a `usize`, and
otherwise gives each length. -/
theorem limits_layout_answers (limits : NetLimits) :
    ∃ answer, fictionet_net.net.limits.Limits.layout limits = ok answer ∧ Laid limits answer := by
  obtain ⟨few, fewRun, enough⟩ := too_few_neighbours_answers limits
  obtain ⟨laid, socketRun, meaning⟩ := socket_layout_spec (sizesOf limits)
  obtain ⟨more, moreRun, summed⟩ := add_spec limits.icmp_messages 4#usize
  obtain ⟨reassembly, reassemblyRun, -⟩ := reassembly_arena_answers limits.packet_bytes
  obtain ⟨first, firstRun, firstIs⟩ := first_message_arena_answers limits.packet_bytes
  rw [← data_for_eq] at firstIs
  unfold fictionet_net.net.limits.Limits.layout fictionet_net.net.limits.FEWEST_PACKET_BYTES
    fictionet_net.net.limits.FEWEST_MESSAGES
  simp only [fewRun, sizes_run, socketRun, reassemblyRun, moreRun, firstRun, IpLayerTop.reasm_slots_eq, bind_ok]
  cases few with
  | true => exact ⟨_, rfl, fun taken => by simpa using enough.mpr ((taken_iff limits).mp taken).2.1⟩
  | false =>
  replace enough := enough.mp rfl
  simp only [Bool.false_eq_true, ↓reduceIte]
  by_cases short : limits.packet_bytes < 68#usize
  · exact ⟨_, ite_eq_left short, fun taken => absurd ((taken_iff limits).mp taken).2.2.1 (by scalar_tac)⟩
  by_cases less : limits.icmp_messages < 4#usize
  · exact ⟨_, (ite_eq_right short).trans (ite_eq_left less),
      fun taken => absurd ((taken_iff limits).mp taken).2.2.2 (by scalar_tac)⟩
  simp only [short, less, ↓reduceIte]
  replace enough := And.intro enough (And.intro (show 68 ≤ limits.packet_bytes.val by scalar_tac)
    (show 4 ≤ limits.icmp_messages.val by scalar_tac))
  cases laid with
  | Err why =>
    refine ⟨_, rfl, ?_⟩
    cases why with
    | InvalidConfig => exact fun taken => meaning ((taken_iff limits).mp taken).1
    | Overflow => exact fun fits => meaning ((fits_iff limits).mp fits).1
  | Ok sockets =>
  obtain ⟨valid, tcp, udp⟩ := meaning
  rw [← each_of_length] at tcp udp
  obtain ⟨places, placesRun, placed⟩ := neighbour_places_answers limits tcp udp
  simp only [placesRun, bind_ok]
  have taken := (taken_iff limits).mpr ⟨valid, enough⟩
  have over : Usize.max < noticesFor limits → Laid limits (.Err .Overflow) :=
    fun long fits => Nat.not_lt.mpr ((fits_iff limits).mp fits).2.1 long
  unfold noticesFor at over
  cases places with
  | none => exact ⟨_, rfl, over (by simp only [SumIs] at placed; omega)⟩
  | some neighbours =>
  obtain ⟨failures, failuresRun, failed⟩ := mul_spec neighbours 2#usize
  simp only [failuresRun, bind_ok]
  simp only [SumIs] at placed
  cases failures with
  | none => exact ⟨_, rfl, over (by simp only [ProdIs] at failed; scalar_tac)⟩
  | some failures =>
  obtain ⟨notices, noticesRun, noticed⟩ := add_spec fictionet_layer_link.OWED_UP failures
  simp only [noticesRun, bind_ok]
  simp only [ProdIs] at failed
  rw [LinkConstants.owed_up_val] at noticed
  cases notices with
  | none => exact ⟨_, rfl, over (by simp only [SumIs] at noticed; scalar_tac)⟩
  | some notices =>
  simp only [SumIs] at noticed
  have count : notices.val = noticesFor limits := by unfold noticesFor; scalar_tac
  simp only [SumIs] at summed
  cases more with
  | none =>
    have fewer : messagesFor limits ≤ messageBytesFor limits := by
      have := Nat.le_mul_of_pos_right limits.icmp_messages.val (show 0 < dataFor limits + 40 by omega)
      unfold messagesFor messageBytesFor endBytesFor; omega
    exact ⟨_, rfl, fun fits => absurd (fewer.trans ((fits_iff limits).mp fits).2.2.2)
      (by unfold messagesFor; scalar_tac)⟩
  | some messages =>
  obtain ⟨_, bytes, again, bytesRun, octets⟩ := ip_octets_answers limits (messages := messages) summed
  cases Library.ok_inj (reassemblyRun.symm.trans again)
  simp only [bytesRun, bind_ok, Bool.or_eq_true, decide_eq_true_eq]
  split at octets
  · next most =>
    refine ⟨_, ite_eq_left most, fun fits => ?_⟩
    have := ((fits_iff limits).mp fits).2.2
    omega
  · next most =>
    exact ⟨_, ite_eq_right most, taken,
      ⟨by rw [← tcp]; scalar_tac, by rw [← udp]; scalar_tac, by rw [← count]; scalar_tac, by rw [← octets.1]; scalar_tac,
        by rw [← octets.2]; scalar_tac⟩,
      tcp, udp, by simpa using placed, count, octets.1, summed, octets.2, firstIs⟩

end NetCalls
