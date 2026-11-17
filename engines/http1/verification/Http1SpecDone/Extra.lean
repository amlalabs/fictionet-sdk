import Http1SpecDone.Room
import Http1SpecDone.Fixes

/-! RFC 9112 6.3, 9.2 and 9.5: surplus response bytes can be inspected or
discarded. The lower layer offers a prefix that fits instead of requiring
the entire accumulated buffer to fit an optional inspection. -/

namespace HttpSpec.SpecDone

open HttpSpec.Interface Http1Spec.Interface

set_option autoImplicit false

/-- The earlier surplus-data feed remains permitted. -/
theorem old_extra_feed_allowed (dcfg : DecoderConfig) (dec : Decoder) (server : Bool)
    (input : Bytes) (conn : Http1Spec.ConnEnd) (ins : List Input)
    (h : CodecFeedsOld dcfg dec server none input conn ins) :
    CodecFeeds dcfg dec server none input conn ins := by
  rcases h with ⟨hne, rfl⟩ | h
  · exact .inl ⟨input, hne, List.prefix_refl _, rfl⟩
  · exact .inr h

/-- Any nonempty prefix of available surplus octets is a feed. -/
theorem extra_prefix_feed (dcfg : DecoderConfig) (dec : Decoder) (server : Bool)
    (input data : Bytes) (conn : Http1Spec.ConnEnd) (hne : data ≠ []) (hp : data <+: input) :
    CodecFeeds dcfg dec server none input conn [.extra data] :=
  .inl ⟨data, hne, hp, rfl⟩

/-- The earlier feed refused a proper prefix even though optional inspection
of the entire surplus buffer might exceed the engine's content budget. -/
theorem old_extra_refuses_prefix (dcfg : DecoderConfig) (dec : Decoder) (server : Bool)
    (data rest : Bytes) (hr : rest ≠ []) :
    ¬ CodecFeedsOld dcfg dec server none (data ++ rest) .open [.extra data] := by
  rintro (⟨_, he⟩ | ⟨_, hc, _⟩)
  · have hl := congrArg List.length (Input.extra.inj (List.singleton_inj.mp he))
    simp only [List.length_append] at hl
    have : rest.length = 0 := by omega
    exact hr (List.length_eq_zero_iff.mp this)
  · exact hc rfl

/-- Surplus octets fit every choice of inspection when their octets and the
three application notifications of a closing client fit. -/
theorem extra_room {cfg : Config} {facts : ApplicationFacts} {s : State} {data : Bytes}
    (hf : QueueFits cfg s) (hu : s.user.length + 3 ≤ cfg.queues.user)
    (hx : s.transport.length + 1 ≤ cfg.queues.transport)
    (ho : s.userOctets + data.length ≤ cfg.queues.userOctets) :
    InputRoom cfg facts s (.extra data) := by
  intro o t ht
  obtain ⟨_, _, hm⟩ := transition_move ht (by simp) (by simp)
  cases hm with
  | extra _ inspect _ _ _ =>
    cases inspect with
    | false =>
      change QueueFits cfg (close (emit s [] []))
      exact Grows.fits (grows_close (emit s [] [])) (by simpa [emit] using hf) (by simpa [emit] using (by omega : s.user.length + 2 ≤ cfg.queues.user))
        (by simpa [emit] using hx)
    | true =>
      change QueueFits cfg (close (emit s [] [.extraData data]))
      have hb : QueueFits cfg (emit s [] [.extraData data]) := by
        refine ⟨hf.1, ?_, ?_, ?_, ?_⟩
        · simp only [emit, List.length_append, List.length_singleton]; omega
        · simpa [emit] using hf.2.2.1
        · simpa [State.userOctets, emit, List.map_append, List.sum_append, UserOut.octets] using ho
        · simpa [State.transportOctets, emit] using hf.2.2.2.2
      exact Grows.fits (grows_close _) hb
        (by simpa only [emit, List.length_append, List.length_singleton] using hu)
        (by simpa [emit] using hx)

/-- At the first surplus-data input, each nonempty prefix is offered. -/
theorem extra_prefix_offered {dcfg : DecoderConfig} {dec : Decoder} {s : State} {w : Wire}
    {data : Bytes} (hs : s.server = false) (hr : s.read = .head) (hp : s.pending = [])
    (ht : w.taken = []) (hne : data ≠ []) (hpre : data <+: w.input) :
    Offered dcfg dec s w (.extra data) := by
  have hside : w.sideIn s = none := by simp [Wire.sideIn, ht, DecoderSide, hs, hp]
  rw [Offered, hr]
  refine ⟨[.extra data], ?_, by simp [ht]⟩
  rw [hside]
  exact extra_prefix_feed _ _ _ _ _ _ hne hpre

/-- With drained queues a client always has room for a nonempty offered
surplus prefix. Its size is bounded by the configured content budget. -/
theorem extra_cut_has_room {cfg : Config} {facts : ApplicationFacts} {dcfg : DecoderConfig}
    {dec : Decoder} {s : State} {w : Wire} (hs : s.server = false) (hr : s.read = .head)
    (hp : s.pending = []) (ht : w.taken = []) (hne : w.input ≠ []) (hf : QueueFits cfg s)
    (hu : s.user = []) (hx : s.transport = []) :
    ∃ data, data ≠ [] ∧ data <+: w.input ∧ data.length ≤ cfg.queues.userOctets ∧
      Offered dcfg dec s w (.extra data) ∧ InputRoom cfg facts s (.extra data) := by
  cases hi : w.input with
  | nil => exact False.elim (hne hi)
  | cons b rest =>
    have hpre : [b] <+: w.input := by rw [hi]; exact ⟨rest, rfl⟩
    have hnon : [b] ≠ [] := by simp
    refine ⟨[b], hnon, (by simp), cfg.queues.userOctetsRoom,
      extra_prefix_offered hs hr hp ht hnon hpre, extra_room hf ?_ ?_ ?_⟩
    · have := cfg.queues.userRoom
      rw [hu]; simp only [List.length_nil]; omega
    · have := cfg.queues.transportRoom
      rw [hx]; simp only [List.length_nil]; omega
    · simpa [State.userOctets, hu] using cfg.queues.userOctetsRoom

#print axioms old_extra_feed_allowed
#print axioms old_extra_refuses_prefix
#print axioms extra_cut_has_room

end HttpSpec.SpecDone
