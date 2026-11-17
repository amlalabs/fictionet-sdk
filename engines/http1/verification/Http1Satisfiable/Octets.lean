import Http1Satisfiable.Cuts
import Http1Satisfiable.Capacity
import Http1Satisfiable.Runs

/-!
# Octet capacity

RFC 9112 9.5: flow control under temporary overload, never an HTTP error for
queue pressure. `QueueFits` bounds the content octets held in the application
queue and in the transport queue, beside the descriptor counts.

* `calls_octets_bounded`: along the accepted calls of every engine that meets
  the obligations, both queues stay within their octet budgets.
* `descriptor_only_holds_any_octets`: the earlier `QueueFits` counted
  descriptors only (`DescriptorFits`), and three admitted steps then held more
  octets than any bound, in one content event. `large_content_is_blocked` and
  `obligations_refuse_large_content`: the present spec leaves that content
  below, as pressure, with no HTTP error.
* `content_room`, `content_cut_has_room`: content that fits has room, and when
  the application queue has room for `n > 0` octets, some offered piece of at
  most `n` octets has room. The lower layer offers every shorter piece
  (`offered_shorter_cut`), so a piece larger than the room is not the cut the
  engine takes.
* `head_room_of`, `head_room`: no stall for heads. An engine with empty queues
  and a free pending slot has room for every head input, in every
  configuration. Heads hold no content octets, so only the descriptor reserves
  of `QueueLimits` matter (`userRoom`, `transportRoom`).
* `closing_417_queues_six`: one head queues six application events, which the
  earlier reserve (`pending + 4 ≤ user`, so `user = 5` allowed) did not hold.
-/

namespace HttpSpec.Interface

open Http1Spec.Interface

set_option autoImplicit false

/-! ## How much one step adds to the queues -/

/-- `t` holds at most `u` more application events and `x` more transport
commands than `s`, no more pending exchanges, and no more content octets in
either queue. -/
structure Grows (s t : State) (u x : Nat) : Prop where
  user : t.user.length ≤ s.user.length + u
  transport : t.transport.length ≤ s.transport.length + x
  pending : t.pending.length ≤ s.pending.length
  userOctets : t.userOctets ≤ s.userOctets
  transportOctets : t.transportOctets ≤ s.transportOctets

theorem Grows.refl (s : State) : Grows s s 0 0 :=
  ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩

/-- Two steps, the later one first. -/
theorem Grows.after {a b c : State} {u1 x1 u2 x2 u x : Nat} (h2 : Grows b c u2 x2)
    (h1 : Grows a b u1 x1) (hu : u1 + u2 ≤ u) (hx : x1 + x2 ≤ x) : Grows a c u x :=
  ⟨by have := h1.user; have := h2.user; omega, by have := h1.transport; have := h2.transport; omega,
    Nat.le_trans h2.pending h1.pending, Nat.le_trans h2.userOctets h1.userOctets,
    Nat.le_trans h2.transportOctets h1.transportOctets⟩

theorem Grows.mono {s t : State} {u x u' x' : Nat} (h : Grows s t u x) (hu : u ≤ u')
    (hx : x ≤ x') : Grows s t u' x' :=
  ⟨by have := h.user; omega, by have := h.transport; omega, h.pending, h.userOctets,
    h.transportOctets⟩

/-- Only the two queues and the pending list count. -/
theorem Grows.same {s b t : State} {u x : Nat} (h : Grows s b u x) (hu : t.user = b.user)
    (ht : t.transport = b.transport) (hp : t.pending.length ≤ b.pending.length) : Grows s t u x :=
  ⟨by rw [hu]; exact h.user, by rw [ht]; exact h.transport, Nat.le_trans hp h.pending,
    by unfold State.userOctets; rw [hu]; exact h.userOctets,
    by unfold State.transportOctets; rw [ht]; exact h.transportOctets⟩

/-- Queued outputs that hold no content octets. -/
theorem grows_emit (s : State) {wire : List TransportOut} {user : List UserOut} {u x : Nat}
    (hu : user.length ≤ u) (hx : wire.length ≤ x) (hou : (user.map UserOut.octets).sum = 0)
    (hox : (wire.map TransportOut.octets).sum = 0) : Grows s (emit s wire user) u x := by
  refine ⟨?_, ?_, Nat.le_refl _, ?_, ?_⟩
  · simp only [emit, List.length_append]; omega
  · simp only [emit, List.length_append]; omega
  · simp only [State.userOctets, emit, List.map_append, List.sum_append, hou]; omega
  · simp only [State.transportOctets, emit, List.map_append, List.sum_append, hox]; omega

theorem Grows.emit_after {s b : State} {u1 x1 u x : Nat} {wire : List TransportOut}
    {user : List UserOut} (hu : u1 + user.length ≤ u) (hx : x1 + wire.length ≤ x)
    (hou : (user.map UserOut.octets).sum = 0) (hox : (wire.map TransportOut.octets).sum = 0)
    (h : Grows s b u1 x1) : Grows s (emit b wire user) u x :=
  Grows.after (grows_emit b (Nat.le_refl _) (Nat.le_refl _) hou hox) h hu hx

theorem Grows.fits {cfg : Config} {s t : State} {u x : Nat} (hg : Grows s t u x)
    (hf : QueueFits cfg s) (hu : s.user.length + u ≤ cfg.queues.user)
    (hx : s.transport.length + x ≤ cfg.queues.transport) : QueueFits cfg t := by
  obtain ⟨h1, _, _, h4, h5⟩ := hf
  exact ⟨Nat.le_trans hg.pending h1, by have := hg.user; omega, by have := hg.transport; omega,
    Nat.le_trans hg.userOctets h4, Nat.le_trans hg.transportOctets h5⟩

/-- A step that adds one pending exchange and at most two application events. -/
structure Grows1 (s t : State) : Prop where
  user : t.user.length ≤ s.user.length + 2
  transport : t.transport.length ≤ s.transport.length
  pending : t.pending.length ≤ s.pending.length + 1
  userOctets : t.userOctets ≤ s.userOctets
  transportOctets : t.transportOctets ≤ s.transportOctets

theorem Grows.one {s b t : State} {u : Nat} (h : Grows s b u 0) (h2 : u ≤ 2)
    (hu : t.user = b.user) (ht : t.transport = b.transport)
    (hp : t.pending.length ≤ s.pending.length + 1) : Grows1 s t :=
  ⟨by rw [hu]; have := h.user; omega, by rw [ht]; exact h.transport, hp,
    by unfold State.userOctets; rw [hu]; exact h.userOctets,
    by unfold State.transportOctets; rw [ht]; exact h.transportOctets⟩

theorem Grows1.fits {cfg : Config} {s t : State} (hg : Grows1 s t) (hf : QueueFits cfg s)
    (hp : s.pending.length + 1 ≤ cfg.queues.pending) (hu : s.user.length + 2 ≤ cfg.queues.user) :
    QueueFits cfg t := by
  obtain ⟨_, _, h3, h4, h5⟩ := hf
  exact ⟨Nat.le_trans hg.pending hp, Nat.le_trans hg.user hu, Nat.le_trans hg.transport h3,
    Nat.le_trans hg.userOctets h4, Nat.le_trans hg.transportOctets h5⟩

/-! ## The helpers of the transitions -/

theorem sum_map_filter_le {α : Type} (f : α → Nat) (p : α → Bool) (l : List α) :
    ((l.filter p).map f).sum ≤ (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    by_cases h : p a = true
    · simp only [List.filter_cons_of_pos h, List.map_cons, List.sum_cons]; omega
    · simp only [List.filter_cons_of_neg h, List.map_cons, List.sum_cons]; omega

@[simp] theorem cancelRequests_server (s : State) : (cancelRequests s).server = s.server := rfl

/-- Canceling unsent request writes only removes transport commands. -/
theorem grows_cancel (s : State) : Grows s (cancelRequests s) 0 0 :=
  ⟨Nat.le_refl _, List.length_filter_le _ _, Nat.le_refl _, Nat.le_refl _,
    sum_map_filter_le _ _ _⟩

theorem grows_close (s : State) : Grows s (close s) 2 1 := by
  unfold close
  dsimp only
  cases hs : s.server
  · simp only [hs, cancelRequests_server, Bool.false_eq_true, ↓reduceIte]
    exact Grows.after (b := cancelRequests s)
      (Grows.emit_after (u := 2) (x := 1) (by simp) (by simp) (by simp [UserOut.octets])
        (by simp [TransportOut.octets])
        ((Grows.refl (cancelRequests s)).same rfl rfl (Nat.zero_le _)))
      (grows_cancel s) (by omega) (by omega)
  · simp only [hs, ↓reduceIte]
    exact Grows.emit_after (u := 2) (x := 1) (by simp) (by simp) (by simp [UserOut.octets])
      (by simp [TransportOut.octets]) ((Grows.refl s).same rfl rfl (Nat.zero_le _))

theorem grows_stopBody (s : State) : Grows s (stopBody s) 1 1 := by
  unfold stopBody
  dsimp only
  split
  · exact Grows.after (b := cancelRequests s)
      (Grows.emit_after (u := 1) (x := 1) (by simp) (by simp) (by simp [UserOut.octets])
        (by simp [TransportOut.octets])
        ((Grows.refl (cancelRequests s)).same rfl rfl (Nat.le_refl _)))
      (grows_cancel s) (by omega) (by omega)
  · exact (grows_cancel s).mono (Nat.zero_le _) (Nat.zero_le _)

theorem grows_handOver (s : State) (h : Handoff) : Grows s (handOver s h) 2 0 := by
  unfold handOver
  refine Grows.emit_after (u := 2) (x := 0) (u1 := 0) (x1 := 0) ?_ ?_ ?_ ?_
    ((Grows.refl s).same rfl rfl (Nat.le_refl _))
  · split <;> simp
  · simp
  · split <;> simp [UserOut.octets]
  · simp

theorem grows_acceptUpgrade (s : State) (h : Handoff) : Grows s (acceptUpgrade s h) 2 0 := by
  unfold acceptUpgrade
  dsimp only
  split
  · exact Grows.after (grows_handOver _ _) ((Grows.refl s).same rfl rfl (Nat.le_refl _))
      (by omega) (by omega)
  · exact ((Grows.refl s).mono (Nat.zero_le _) (Nat.zero_le _)).same rfl rfl (Nat.le_refl _)

theorem grows_finishReceive (s : State) (rd : Receiving) (tr : List Field) :
    Grows s (finishReceive s rd tr) 3 1 := by
  have hd : ∀ d : State,
      d.user = s.user ++ (if rd.discardContent = true then []
        else [UserOut.endMessage rd.exchange.number tr]) →
      d.transport = s.transport ++ [] → d.pending.length ≤ s.pending.length → Grows s d 1 0 := by
    intro d hu ht hp
    exact Grows.same (b := emit s [] (if rd.discardContent = true then []
        else [UserOut.endMessage rd.exchange.number tr]))
      (grows_emit s (by split <;> simp) (by simp) (by split <;> simp [UserOut.octets]) (by simp))
      hu ht hp
  unfold finishReceive
  dsimp only
  split
  · exact Grows.after (grows_close _) (hd _ rfl rfl (by simp [update, emit])) (by omega) (by omega)
  · exact (hd _ rfl rfl (by simp [update, emit])).mono (by omega) (by omega)

theorem grows_receiveInterim (cfg : Config) (s : State) (e : Exchange) (r : Response) (d : Bool) :
    Grows s (receiveInterim cfg s e r d) 2 0 := by
  unfold receiveInterim
  dsimp only
  refine Grows.emit_after (u := 2) (x := 0) (u1 := 1) (x1 := 0) ?_ ?_ ?_ ?_ ?_
  · split <;> simp
  · simp
  · split <;> simp [UserOut.octets]
  · simp
  · split
    · split
      · split
        · exact Grows.same (b := emit s [] [.bodyMayProceed e.number])
            (grows_emit s (by simp) (by simp) (by simp [UserOut.octets]) (by simp))
            rfl rfl (Nat.le_refl _)
        · exact ((Grows.refl s).mono (Nat.zero_le _) (Nat.zero_le _)).same rfl rfl (Nat.le_refl _)
      · exact ((Grows.refl s).mono (Nat.zero_le _) (Nat.zero_le _)).same rfl rfl (Nat.le_refl _)
    · exact ((Grows.refl s).mono (Nat.zero_le _) (Nat.zero_le _)).same rfl rfl (Nat.le_refl _)

theorem grows_receiveResponse (cfg : Config) (s : State) (e : Exchange) (rest : List Exchange)
    (r : Response) (kind : BodyKind) (persist : Bool) (hp : s.pending = e :: rest) :
    Grows s (receiveResponse cfg s e rest r kind persist) 6 2 := by
  have hstop : ∀ (b : State) (c : Bool), b.user = s.user → b.transport = s.transport →
      b.pending = rest → Grows s (if c = true then stopBody b else b) 1 1 := by
    intro b c hu ht hpb
    have hb : Grows s b 0 0 :=
      (Grows.refl s).same hu ht (by rw [hpb, hp]; exact Nat.le_succ _)
    split
    · exact Grows.after (grows_stopBody b) hb (by omega) (by omega)
    · exact hb.mono (by omega) (by omega)
  have hfin : ∀ (base t : State) (rd : Receiving) (c : Bool), Grows s base 3 1 →
      t.user = base.user → t.transport = base.transport →
      t.pending.length ≤ base.pending.length →
      Grows s (if c = true then finishReceive base rd [] else t) 6 2 := by
    intro base t rd c hb hu ht hpl
    split
    · exact Grows.after (grows_finishReceive base rd []) hb (by omega) (by omega)
    · exact (hb.same hu ht hpl).mono (by omega) (by omega)
  unfold receiveResponse
  dsimp only
  refine hfin _ _ _ _ ?_ ?_ ?_ ?_
  · refine Grows.emit_after (u := 3) (x := 1) (u1 := 1) (x1 := 1) ?_ ?_ ?_ ?_ ?_
    · split <;> simp
    · simp
    · split <;> simp [UserOut.octets]
    · simp
    · refine hstop _ _ ?_ ?_ ?_ <;> rfl
  · rfl
  · rfl
  · exact Nat.le_refl _

/-! ## No stall for heads -/

/-- The inputs that start a message: a request head, a rejected request, or a
response head. -/
def headInput : Input → Bool
  | .requestHead _ _ | .rejectedRequest _ _ _ | .rejectedHead _ _ | .responseHead _ _ => true
  | _ => false

/-- A head input has room when one pending slot, six application events and two
transport commands fit. A head holds no content octets, so the octet budgets do
not matter. -/
theorem head_room_of {cfg : Config} {facts : ApplicationFacts} {s : State} {i : Input}
    (hi : headInput i = true) (hf : QueueFits cfg s)
    (hp : s.pending.length + 1 ≤ cfg.queues.pending)
    (hu : s.user.length + 6 ≤ cfg.queues.user)
    (hx : s.transport.length + 2 ≤ cfg.queues.transport) : InputRoom cfg facts s i := by
  intro o t ht
  have hu2 : s.user.length + 2 ≤ cfg.queues.user := by omega
  obtain ⟨_, _, hm⟩ := transition_move ht (by rintro rfl; cases hi) (by rintro rfl; cases hi)
  cases hm
  case serverHead =>
    refine Grows1.fits (Grows.one (b := emit s [] _)
      (grows_emit (u := 2) (x := 0) s ?_ ?_ ?_ ?_) (Nat.le_refl _) rfl rfl ?_) hf hp hu2
    · split <;> simp
    · simp
    · split <;> simp [UserOut.octets]
    · simp
    · simp [receiveRequest, emit, active]
  case serverRejected =>
    exact Grows1.fits (Grows.one (Grows.refl s) (by omega) rfl rfl (by simp)) hf hp hu2
  case serverRejectedFramed =>
    exact Grows1.fits (Grows.one (Grows.refl s) (by omega) rfl rfl (by simp)) hf hp hu2
  case clientRejected =>
    exact Grows.fits (u := 6) (x := 2) (Grows.after (grows_close _)
      (grows_emit (u := 1) (x := 0) s (by simp) (by simp) (by simp [UserOut.octets]) (by simp))
      (by omega) (by omega)) hf hu hx
  case clientInvalidUpgrade =>
    exact Grows.fits (u := 6) (x := 2) (Grows.after (grows_close _)
      (grows_emit (u := 1) (x := 0) s (by simp) (by simp) (by simp [UserOut.octets]) (by simp))
      (by omega) (by omega)) hf hu hx
  case clientTunnel =>
    rename_i hpend _ _ _ _
    exact Grows.fits (u := 6) (x := 2) (Grows.after (grows_handOver _ _)
      (Grows.emit_after (u := 1) (x := 0) (by simp) (by simp) (by simp [UserOut.octets]) (by simp)
        ((Grows.refl s).same rfl rfl (by rw [hpend]; exact Nat.le_succ _)))
      (by omega) (by omega)) hf hu hx
  case clientUpgrade =>
    rename_i hpend _
    exact Grows.fits (u := 6) (x := 2) (Grows.after (grows_acceptUpgrade _ _)
      (Grows.emit_after (u := 1) (x := 0) (by simp) (by simp) (by simp [UserOut.octets]) (by simp)
        ((Grows.refl s).same rfl rfl (by rw [hpend]; exact Nat.le_succ _)))
      (by omega) (by omega)) hf hu hx
  case clientInterim =>
    split
    · exact Grows.fits (u := 6) (x := 2) (Grows.after (grows_close _)
        (Grows.emit_after (u := 3) (x := 0) (by simp) (by simp) (by simp [UserOut.octets])
          (by simp) ((grows_receiveInterim cfg s _ _ _).same rfl rfl (Nat.le_refl _)))
        (by omega) (by omega)) hf hu hx
    · exact Grows.fits (u := 6) (x := 2)
        ((grows_receiveInterim cfg s _ _ _).mono (by omega) (by omega)) hf hu hx
  case clientFinal =>
    exact Grows.fits (grows_receiveResponse cfg s _ _ _ _ _ (by assumption)) hf hu hx
  all_goals cases hi

/-- No stall for heads: an engine with empty queues and a free pending slot has
room for every head input, in every configuration (`QueueLimits.userRoom`,
`QueueLimits.transportRoom`). -/
theorem head_room {cfg : Config} {facts : ApplicationFacts} {s : State} {i : Input}
    (hi : headInput i = true) (hf : QueueFits cfg s) (hu : s.user = []) (hx : s.transport = [])
    (hp : s.pending.length < cfg.queues.pending) : InputRoom cfg facts s i := by
  have h1 := cfg.queues.userRoom
  have h2 := cfg.queues.pendingRoom
  have h3 := cfg.queues.transportRoom
  refine head_room_of hi hf hp ?_ ?_
  · rw [hu]; simp only [List.length_nil]; omega
  · rw [hx]; simp only [List.length_nil]; omega

/-! ## Content -/

theorem dataState_fits {cfg : Config} {s : State} {rd : Receiving} {d : Bytes}
    (hf : QueueFits cfg s) (hu : s.user.length + 1 ≤ cfg.queues.user)
    (ho : s.userOctets + d.length ≤ cfg.queues.userOctets) : QueueFits cfg (dataState s rd d) := by
  obtain ⟨h1, _, h3, _, h5⟩ := hf
  have hlen : (dataState s rd d).user.length ≤ s.user.length + 1 := by
    simp only [dataState, emit, active, update, List.length_append]
    split <;> simp
  have hoct : (dataState s rd d).userOctets ≤ s.userOctets + d.length := by
    simp only [dataState, emit, active, update, State.userOctets, List.map_append, List.sum_append]
    split <;> simp [UserOut.octets]
  have hp : (dataState s rd d).pending.length = s.pending.length := by
    simp [dataState, emit, active, update]
  have ht : (dataState s rd d).transport = s.transport := by
    simp [dataState, emit, active, update]
  refine ⟨by rw [hp]; exact h1, by omega, by rw [ht]; exact h3, by omega, ?_⟩
  unfold State.transportOctets
  rw [ht]
  exact h5

/-- Content has room when one more application event and its octets fit. -/
theorem content_room {cfg : Config} {facts : ApplicationFacts} {s : State} {d : Bytes}
    (hf : QueueFits cfg s) (hu : s.user.length + 1 ≤ cfg.queues.user)
    (ho : s.userOctets + d.length ≤ cfg.queues.userOctets) :
    InputRoom cfg facts s (.content d) := by
  intro o t ht
  obtain ⟨_, _, hm⟩ := transition_move ht (by simp) (by simp)
  rcases move_content hm with ⟨rd, _, rfl⟩ | ⟨_, rfl⟩
  · exact dataState_fits hf hu ho
  · exact hf

theorem each2_mem_right {α β : Type} {r : α → β → Prop} {as : List α} {bs : List β} {b : β}
    (h : Http1Spec.Each2 r as bs) (hb : b ∈ bs) : ∃ a ∈ as, r a b := by
  induction h with
  | nil => cases hb
  | cons hab _ ih =>
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ⟨_, List.mem_cons_self, hab⟩
    · obtain ⟨a, ha, hr⟩ := ih hb
      exact ⟨a, List.mem_cons_of_mem _ ha, hr⟩

/-- An empty `.content []` is never offered. -/
theorem offered_content_nonempty {dcfg : DecoderConfig} {dec : Decoder} {s : State} {w : Wire}
    {d : Bytes} (h : Offered dcfg dec s w (.content d)) : d ≠ [] := by
  have key : (∃ ins, CodecFeeds dcfg dec s.server (w.sideIn s) w.input w.conn ins ∧
      w.taken ++ [.content d] <+: ins) → d ≠ [] := by
    rintro ⟨ins, hf, hp⟩
    have hm : Input.content d ∈ ins := hp.subset (by simp)
    unfold CodecFeeds at hf
    split at hf
    · obtain ⟨blanks, cut, evs, eof, _, hrc, he2, heof, rfl⟩ := hf
      rcases List.mem_append.mp hm with hm | hm
      · rcases List.mem_append.mp hm with hm | hm
        · cases (List.mem_replicate.mp hm).2
        · obtain ⟨ev, hev, hr⟩ := each2_mem_right he2 hm
          cases codecInput_content hr
          exact hrc.2 d hev
      · split at heof
        · obtain ⟨i, hi, rfl⟩ := heof
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
          subst hm
          obtain ⟨c, hc⟩ := eofInput_eof hi
          cases hc
        · split at heof <;> rw [heof] at hm <;> simp at hm
    · rcases hf with ⟨_, _, _, rfl⟩ | ⟨_, _, i, hi, rfl⟩
      · simp at hm
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        subst hm
        obtain ⟨c, hc⟩ := eofInput_eof hi
        cases hc
  unfold Offered at h
  generalize s.read = rs at h
  cases rs <;> dsimp only at h
  · exact key h
  · exact key h
  · obtain ⟨_, l, hi⟩ := h
    obtain ⟨c, hc⟩ := eofInput_eof hi
    cases hc
  · rcases h with ⟨d', hd', _, he⟩ | ⟨_, l, hi⟩
    · cases he; exact hd'
    · obtain ⟨c, hc⟩ := eofInput_eof hi
      cases hc

/-- When the application queue has room for one more event and for `n > 0`
content octets, and content is offered, some offered piece of at most `n`
octets has room. With `Obligations.consumes` the engine takes it. A piece larger
than the room is not the cut the engine takes (RFC 9112 2.2, 6.3, 7.1, 9.5). -/
theorem content_cut_has_room {cfg : Config} {facts : ApplicationFacts} {dcfg : DecoderConfig}
    {dec : Decoder} {s : State} {w : Wire} {d : Bytes} {n : Nat} (hf : QueueFits cfg s)
    (hu : s.user.length + 1 ≤ cfg.queues.user) (hn : 0 < n)
    (ho : s.userOctets + n ≤ cfg.queues.userOctets) (hoff : Offered dcfg dec s w (.content d)) :
    ∃ d', d' ≠ [] ∧ d' <+: d ∧ d'.length ≤ n ∧ Offered dcfg dec s w (.content d') ∧
      InputRoom cfg facts s (.content d') := by
  have hd := offered_content_nonempty hoff
  have hne : d.take n ≠ [] := by
    cases d with
    | nil => exact absurd rfl hd
    | cons a t =>
      cases n with
      | zero => exact absurd hn (Nat.lt_irrefl 0)
      | succ m => simp
  have hlen : (d.take n).length ≤ n := List.length_take_le n d
  refine ⟨d.take n, hne, List.take_prefix n d, hlen, ?_, content_room hf hu (by omega)⟩
  refine offered_shorter_cut (d2 := d.drop n) hne ?_
  rw [List.take_append_drop]
  exact hoff

/-! ## The octet bound along an engine's calls -/

/-- Every engine that meets the obligations keeps both queues within their
octet budgets, along its accepted calls. -/
theorem calls_octets_bounded {σ ε : Type} {cfg : Config} {facts : ApplicationFacts}
    {sf : SendFacts} {dcfg : DecoderConfig} {dec : Decoder} {enc : Encoder ε} {impl : Engine σ ε}
    (h : Obligations cfg facts sf dcfg dec enc impl) {st : σ} (hc : Calls impl st) :
    (impl.view st).userOctets ≤ cfg.queues.userOctets ∧
      (impl.view st).transportOctets ≤ cfg.queues.transportOctets :=
  (obligations_calls_fits h hc).2.2.2

/-! ## Descriptor counts alone bound no octets -/

/-- The earlier `QueueFits`: descriptor counts only. -/
def DescriptorFits (cfg : Config) (s : State) : Prop :=
  s.pending.length ≤ cfg.queues.pending ∧ s.user.length ≤ cfg.queues.user ∧
    s.transport.length ≤ cfg.queues.transport

theorem QueueFits.descriptors {cfg : Config} {s : State} (h : QueueFits cfg s) :
    DescriptorFits cfg s := ⟨h.1, h.2.1, h.2.2.1⟩

/-- A chunked request (RFC 9112 7.1). -/
def octReq : Request :=
  { Http1Spec.exRequest with
    method := bytes "POST"
    headers := [⟨bytes "Host", bytes "a"⟩, ⟨bytes "Transfer-Encoding", bytes "chunked"⟩] }

def octExchange : Exchange := exchange (initial true) octReq (.chunked []) true

def octReading : Receiving := { exchange := octExchange, kind := .chunked [] }

/-- A server after that request's head. -/
def octHead : State := receiveRequest (initial true) octReq (.chunked []) true

/-- The application took the head: the body is being read and both queues are
empty. -/
def octBody : State := { octHead with user := octHead.user.drop 1 }

theorem octHead_step (cfg : Config) (facts : ApplicationFacts) :
    Transition cfg facts (initial true) (.requestHead octReq (.chunked [])) .silent octHead :=
  .move _ _ _ rfl (.serverHead _ _ _ true rfl rfl rfl rfl rfl
    (by unfold Persists; rw [ite_eq_right (by decide), ite_eq_left (by decide)])
    (by decide) (by decide) rfl)

theorem octBody_step (cfg : Config) (facts : ApplicationFacts) :
    Transition cfg facts octHead .drainUser (.user octHead.user.head?) octBody :=
  .drainUser octHead

theorem octData_step (cfg : Config) (facts : ApplicationFacts) (d : Bytes) (hd : d ≠ []) :
    Transition cfg facts octBody (.content d) .silent (dataState octBody octReading d) :=
  .move _ _ _ rfl (.receiveData _ octReading d rfl ⟨List.length_pos_iff.mpr hd, trivial⟩)

/-- Under the earlier `QueueFits`, three admitted steps hold more content
octets than any bound: a head, the application's drain, and one content event
of `bound + 1` octets. One descriptor holds them all. -/
theorem descriptor_only_holds_any_octets (cfg : Config) (facts : ApplicationFacts) (bound : Nat) :
    ∃ d : Bytes,
      Transition cfg facts (initial true) (.requestHead octReq (.chunked [])) .silent octHead ∧
      Transition cfg facts octHead .drainUser (.user octHead.user.head?) octBody ∧
      Transition cfg facts octBody (.content d) .silent (dataState octBody octReading d) ∧
      DescriptorFits cfg octHead ∧ DescriptorFits cfg octBody ∧
      DescriptorFits cfg (dataState octBody octReading d) ∧
      bound < (dataState octBody octReading d).userOctets := by
  have hu := cfg.queues.userRoom
  have hp := cfg.queues.pendingRoom
  refine ⟨List.replicate (bound + 1) 97, octHead_step cfg facts, octBody_step cfg facts,
    octData_step cfg facts _ (by simp), ?_, ?_, ?_, ?_⟩
  · change 1 ≤ cfg.queues.pending ∧ 1 ≤ cfg.queues.user ∧ 0 ≤ cfg.queues.transport
    exact ⟨hp, by omega, Nat.zero_le _⟩
  · change 1 ≤ cfg.queues.pending ∧ 0 ≤ cfg.queues.user ∧ 0 ≤ cfg.queues.transport
    exact ⟨hp, Nat.zero_le _, Nat.zero_le _⟩
  · change 1 ≤ cfg.queues.pending ∧ 1 ≤ cfg.queues.user ∧ 0 ≤ cfg.queues.transport
    exact ⟨hp, by omega, Nat.zero_le _⟩
  · have hq : (dataState octBody octReading (List.replicate (bound + 1) 97)).user =
        [.content 0 (List.replicate (bound + 1) 97)] := rfl
    simp [State.userOctets, hq, UserOut.octets]

/-- The present spec does not admit content beyond the octet budget. -/
theorem large_content_not_admissible (cfg : Config) (facts : ApplicationFacts) (d : Bytes)
    (hd : cfg.queues.userOctets < d.length) : ¬ Admissible cfg facts octBody (.content d) := by
  rintro ⟨o, t, ht, hf⟩
  obtain ⟨_, _, hm⟩ := transition_move ht (by simp) (by simp)
  rcases move_content hm with ⟨rd, hr, rfl⟩ | ⟨hr, _⟩
  · have hrd : rd = octReading := by
      have : ReadState.body octReading = .body rd := hr
      cases this; rfl
    subst hrd
    have ho := hf.2.2.2.1
    have hq : (dataState octBody octReading d).user = [.content 0 d] := rfl
    simp [State.userOctets, hq, UserOut.octets] at ho
    omega
  · cases hr

/-- It is pressure, not an HTTP error: the lower layer keeps the content
(`blocked`), and no error response is queued (RFC 9112 9.5). -/
theorem large_content_is_blocked {σ ε : Type} (cfg : Config) (facts : ApplicationFacts)
    (sf : SendFacts) (enc : Encoder ε) (writing : Option ε) (d : Bytes)
    (hd : cfg.queues.userOctets < d.length) :
    RefusalOk cfg facts sf enc writing octBody (.content d)
      (Submission.blocked (.content d) : Submission σ) := by
  have hne : d ≠ [] := by rintro rfl; simp at hd
  exact ⟨rfl, rfl, ⟨_, _, octData_step cfg facts d hne⟩,
    .inl (large_content_not_admissible cfg facts d hd)⟩

/-- No engine that meets the obligations takes it. -/
theorem obligations_refuse_large_content {σ ε : Type} {cfg : Config} {facts : ApplicationFacts}
    {sf : SendFacts} {dcfg : DecoderConfig} {dec : Decoder} {enc : Encoder ε} {impl : Engine σ ε}
    (h : Obligations cfg facts sf dcfg dec enc impl) (st : σ) (hv : impl.view st = octBody)
    (d : Bytes) (hd : cfg.queues.userOctets < d.length) :
    (impl.step st (.content d)).isAccepted = false := by
  have hs := h.step st (.content d)
  cases hstep : impl.step st (.content d) with
  | accepted st' o =>
    rw [hstep] at hs
    exact absurd ⟨o, _, hv ▸ hs⟩ (large_content_not_admissible cfg facts d hd)
  | _ => rfl

/-! ## One head queues six application events -/

/-- A request with `Expect: 100-continue` and five octets of content. -/
def expectReq : Request :=
  { Http1Spec.exRequest with
    method := bytes "PUT"
    headers := [⟨bytes "Host", bytes "a"⟩, ⟨bytes "Content-Length", bytes "5"⟩,
      ⟨bytes "Expect", bytes "100-continue"⟩] }

def expectExchange : Exchange := exchange (initial false) expectReq (.length 5) true

/-- A client that sent that request's head and waits for 100 before the
content. Both queues are empty. -/
def waitingClient : State :=
  { initial false with
    pending := [expectExchange]
    nextNumber := 1
    write := .body { exchange := expectExchange, kind := .length 5, waiting := some 1000 } }

/-- 417 with `Connection: close` and no content (RFC 9110 10.1.1, 15.5.18; RFC
9112 9.6). -/
def closing417 : Response :=
  { version := ⟨1, 1⟩, status := 417, reason := []
    headers := [⟨bytes "Connection", bytes "close"⟩, ⟨bytes "Content-Length", bytes "0"⟩]
    content := [], codings := some [], trailers := [] }

set_option maxRecDepth 8192 in
/-- With empty queues, that response head queues six application events
(`stoppedBody`, `responseHead`, `repeatWithoutExpect`, `endMessage`, `recovery`,
`closed`), on every transition the spec has for it. The earlier reserve,
`pending + 4 ≤ user`, allowed `pending = 1` with `user = 5`, where this legal
head never fit: a stall that is neither flow control nor an error. -/
theorem closing_417_queues_six (cfg : Config) (facts : ApplicationFacts) :
    waitingClient.user = [] ∧ waitingClient.transport = [] ∧ waitingClient.pending.length = 1 ∧
    (∃ o t, Transition cfg facts waitingClient (.responseHead closing417 (.length 0)) o t) ∧
    ∀ o t, Transition cfg facts waitingClient (.responseHead closing417 (.length 0)) o t →
      t.user.length = 6 := by
  have hpers : ∀ p, Persists closing417.version closing417.headers p → p = false := by
    intro p h
    unfold Persists at h
    rw [ite_eq_left (by decide)] at h
    exact h
  refine ⟨rfl, rfl, rfl, ⟨.silent, _, .move _ _ _ rfl
    (.clientFinal _ expectExchange [] closing417 (.length 0) false rfl rfl rfl (by decide)
      (by decide) (by decide) (by decide) rfl rfl
      (by unfold Persists; rw [ite_eq_left (by decide)]))⟩, ?_⟩
  intro o t ht
  obtain ⟨_, _, hm⟩ := transition_move ht (by simp) (by simp)
  obtain ⟨e, rest, p, hp, hps, rfl⟩ := move_responseHead hm (by decide) (by decide) (by decide)
  have hp' : [expectExchange] = e :: rest := hp
  cases hp'
  cases hpers p hps
  rfl

#print axioms head_room_of
#print axioms head_room
#print axioms content_room
#print axioms content_cut_has_room
#print axioms calls_octets_bounded
#print axioms descriptor_only_holds_any_octets
#print axioms large_content_not_admissible
#print axioms large_content_is_blocked
#print axioms obligations_refuse_large_content
#print axioms closing_417_queues_six

end HttpSpec.Interface
