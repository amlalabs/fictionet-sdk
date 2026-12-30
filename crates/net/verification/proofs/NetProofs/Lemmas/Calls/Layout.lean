import NetProofs.Acceptance.NewMemory
import IpLayer.Top.ArenaParts
import LinkLayer.Effect.Constants
import StackProofs.Lemmas.SameVec
import StackProofs.Top.IpArenas
import StackProofs.Top.SocketLayout

/-! # `Limits::layout`: how long each arena of a network is, for every limit

The one place its body, and those of the sums it takes, are opened. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open NetAccept (NetLimits dataFor messageBytesFor neighboursFor noticesFor reassemblyFor sizesOf)
open SameVec (thenOk)
open StackTop (message_arena_answers reassembly_arena_answers)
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

/-- The limits the layers take, with more places for neighbours than for default routers, packets of 68 octets and four
messages at least. -/
theorem taken_iff (limits : NetLimits) : NetAccept.Taken limits ↔
    Valid (sizesOf limits) ∧ fictionet_layer_link.nd.ROUTERS6.val < neighboursFor limits ∧
      68 ≤ limits.packet_bytes.val ∧ 4 ≤ limits.icmp_messages.val :=
  ⟨fun ⟨resets, receive, send, entries, payload, rest⟩ => ⟨⟨resets, receive, send, entries, payload⟩, rest⟩,
    fun ⟨⟨resets, receive, send, entries, payload⟩, rest⟩ => ⟨resets, receive, send, entries, payload, rest⟩⟩

/-- Every length fits a `usize`. -/
theorem fits_iff (limits : NetLimits) :
    NetAccept.Fits limits ↔ Fits (sizesOf limits) ∧
      noticesFor limits ≤ Usize.max ∧ reassemblyFor limits ≤ Usize.max ∧ messageBytesFor limits ≤ Usize.max := by
  unfold NetAccept.Fits Fits rowRuns
  constructor
  · rintro ⟨allBytes, allRuns, bytes, runs, queues, metas, octets, rest⟩
    exact ⟨⟨bytes, allBytes, (Nat.le_add_right _ _).trans runs, runs, allRuns, queues, metas, octets⟩, rest⟩
  · rintro ⟨⟨bytes, allBytes, _, runs, allRuns, queues, metas, octets⟩, rest⟩
    exact ⟨allBytes, allRuns, bytes, runs, queues, metas, octets, rest⟩

/-- What `layout` answers for `limits`. -/
def Laid (limits : NetLimits) :
    core.result.Result fictionet_net.net.limits.Layout sockets.layout.LayoutError → Prop
  | .Ok need => NetAccept.Taken limits ∧ NetAccept.Fits limits ∧ Exact (sizesOf limits) need.sockets ∧
      need.neighbors.val = neighboursFor limits ∧ need.link_notices.val = noticesFor limits ∧
      need.reassembly.val = reassemblyFor limits ∧ need.messages = limits.icmp_messages ∧
      need.message_bytes.val = messageBytesFor limits
  | .Err .InvalidConfig => ¬ NetAccept.Taken limits
  | .Err .Overflow => NetAccept.Taken limits ∧ ¬ NetAccept.Fits limits

/-- The sizes are the ones `build` hands on. -/
theorem sizes_run (limits : NetLimits) : fictionet_net.net.limits.Limits.config limits = ok (sizesOf limits) := by
  unfold fictionet_net.net.limits.Limits.config
  rfl

private theorem too_few_neighbours_answers (limits : NetLimits) :
    ∃ few, fictionet_net.net.limits.Limits.too_few_neighbors limits = ok few ∧
      (few = false ↔ fictionet_layer_link.nd.ROUTERS6.val < neighboursFor limits) := by
  have fewest : fictionet_net.net.limits.FEWEST_NEIGHBORS = ok 3#usize := by
    unfold fictionet_net.net.limits.FEWEST_NEIGHBORS
    rw [LinkEffect.routers6_eq]
    obtain ⟨sum, run, value⟩ := Library.ok_of_spec (Usize.add_spec (x := 2#usize) (y := 1#usize) (by scalar_tac))
    exact run.trans (congrArg ok (UScalar.eq_of_val_eq (by simpa using value)))
  unfold fictionet_net.net.limits.Limits.too_few_neighbors neighboursFor
  rw [LinkEffect.routers6_eq]
  cases limits.neighbors with
  | ForSockets => exact ⟨false, rfl, by simp⟩
  | Set count =>
    refine ⟨_, thenOk fewest rfl, ?_⟩
    simp only [decide_eq_false_iff_not]
    scalar_tac

/-- The places for neighbours, or `none` past `usize`. -/
private theorem neighbour_places_answers (limits : NetLimits) :
    ∃ places, fictionet_net.net.limits.Limits.neighbor_places limits = ok places ∧
      SumIs 0 (neighboursFor limits) places := by
  unfold fictionet_net.net.limits.Limits.neighbor_places neighboursFor
  cases limits.neighbors with
  | Set count => exact ⟨some count, rfl, (Nat.zero_add _).symm⟩
  | ForSockets =>
    obtain ⟨sum, run, value⟩ := add_spec limits.tcp.connections limits.udp.sockets
    simp only [run, bind_ok, fictionet_net.net.limits.NEIGHBORS]
    cases sum <;> simp only [SumIs] at value ⊢
    · exact ⟨none, rfl, by simp only; omega⟩
    · split <;> simp only [bind_ok] <;> split <;> refine ⟨_, rfl, ?_⟩ <;> simp only <;> scalar_tac

/-- The octets of IP's memory: they are `usize::MAX` exactly when a `usize` does not hold them, as neither of the
numbers here can be that one: divided by nine, and by two, they leave another remainder. -/
private theorem ip_octets_answers (limits : NetLimits) :
    ∃ reassembly bytes, reassembly_arena limits.packet_bytes = ok reassembly ∧
      message_arena limits.packet_bytes limits.icmp_messages = ok bytes ∧
      if reassembly = core.num.Usize.MAX ∨ bytes = core.num.Usize.MAX then
        Usize.max < reassemblyFor limits ∨ Usize.max < messageBytesFor limits
      else reassembly.val = reassemblyFor limits ∧ bytes.val = messageBytesFor limits := by
  obtain ⟨reassembly, run, value⟩ := reassembly_arena_answers limits.packet_bytes
  obtain ⟨bytes, run', value'⟩ := message_arena_answers limits.packet_bytes limits.icmp_messages
  refine ⟨reassembly, bytes, run, run', ?_⟩
  rw [← data_for_eq, ← reassembly_for_eq] at value
  rw [← data_for_eq, ← messageBytesFor] at value'
  have most (x : Usize) : x = core.num.Usize.MAX ↔ x.val = Usize.max := by scalar_tac
  have odd : Usize.max % 2 = 1 ∧ Usize.max % 9 ≠ 1 := by
    rcases System.Platform.numBits_eq with bits | bits <;> simp [Usize.max, Usize.numBits, bits]
  have ninth : reassemblyFor limits % 9 = 1 := by unfold reassemblyFor dataFor; omega
  have even' : messageBytesFor limits % 2 = 0 := by
    unfold messageBytesFor
    rw [Nat.mul_mod, show (dataFor limits + 40) % 2 = 0 by unfold dataFor; omega]
    simp
  simp only [most]
  split <;> omega

/-- **`layout` is exact, for every limit**: it refuses exactly the limits the layers do not take, too few places for
neighbours or messages and too short packets, answers `Overflow` exactly when a length does not fit a `usize`, and
otherwise gives each length. -/
theorem limits_layout_answers (limits : NetLimits) :
    ∃ answer, fictionet_net.net.limits.Limits.layout limits = ok answer ∧ Laid limits answer := by
  obtain ⟨few, fewRun, enough⟩ := too_few_neighbours_answers limits
  obtain ⟨laid, socketRun, meaning⟩ := socket_layout_spec (sizesOf limits)
  obtain ⟨places, placesRun, placed⟩ := neighbour_places_answers limits
  obtain ⟨reassembly, bytes, reassemblyRun, bytesRun, octets⟩ := ip_octets_answers limits
  unfold fictionet_net.net.limits.Limits.layout fictionet_net.net.limits.FEWEST_PACKET_BYTES
    fictionet_net.net.limits.FEWEST_MESSAGES
  simp only [fewRun, sizes_run, socketRun, placesRun, reassemblyRun, bytesRun, IpLayerTop.reasm_slots_eq, bind_ok]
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
    | Overflow => exact ⟨(taken_iff limits).mpr ⟨meaning.1, enough⟩, fun fits => meaning.2 ((fits_iff limits).mp fits).1⟩
  | Ok sockets =>
  obtain ⟨valid, fits, exact_⟩ := meaning
  have taken := (taken_iff limits).mpr ⟨valid, enough⟩
  have over : Usize.max < noticesFor limits → Laid limits (.Err .Overflow) :=
    fun long => ⟨taken, fun fits => Nat.not_lt.mpr ((fits_iff limits).mp fits).2.1 long⟩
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
  rw [LinkEffect.owed_up_eq] at noticed
  cases notices with
  | none => exact ⟨_, rfl, over (by simp only [SumIs] at noticed; scalar_tac)⟩
  | some notices =>
  simp only [SumIs] at noticed
  have count : notices.val = noticesFor limits := by unfold noticesFor; scalar_tac
  simp only [Bool.or_eq_true, decide_eq_true_eq]
  split at octets
  · next most =>
    refine ⟨_, ite_eq_left most, taken, fun fits => ?_⟩
    have := ((fits_iff limits).mp fits).2.2
    omega
  · next most =>
    exact ⟨_, ite_eq_right most, taken,
      (fits_iff limits).mpr ⟨fits, by rw [← count]; scalar_tac, by rw [← octets.1]; scalar_tac, by rw [← octets.2]; scalar_tac⟩,
      exact_, by simpa using placed, count, octets.1, rfl, octets.2⟩

end NetCalls
