import Http1Satisfiable.Steps

/-!
# The invariant holds along `Fed`, so every offered input is taken

`fed_inv`: every state and wire `Fed` reaches satisfy `Inv`. With
`next_of_offered` and `next_step`, the engine takes every input the lower layer
offers (`satEngine_consumes`).
-/

namespace HttpSpec.Interface

open Http1Spec.Interface

set_option autoImplicit false

/-! ## The client's decoder side -/

/-- What `DecoderSide` reads from a client's oldest request. -/
def PendKey (s : State) : Option (Bytes × List Field) :=
  s.pending.head?.map (fun e => (e.request.method, e.request.headers))

theorem decoderSide_eq {s t : State} (hs : t.server = s.server) (hk : PendKey t = PendKey s) :
    DecoderSide t = DecoderSide s := by
  unfold DecoderSide
  rw [hs]
  split
  · rfl
  · unfold PendKey at hk
    cases ht : t.pending.head? <;> cases hs' : s.pending.head? <;> simp_all

theorem pendKey_update (s : State) (n : Nat) (f : Exchange → Exchange)
    (hf : ∀ e, (f e).request.method = e.request.method ∧ (f e).request.headers = e.request.headers) :
    PendKey (update s n f) = PendKey s := by
  unfold PendKey update
  cases hp : s.pending with
  | nil => simp
  | cons e es =>
    simp only [List.map_cons, List.head?_cons, Option.map_some]
    split
    · rw [(hf e).1, (hf e).2]
    · rfl

theorem pendKey_append (s t : State) (e : Exchange) (ht : t.pending = s.pending ++ [e])
    (hne : s.pending ≠ []) : PendKey t = PendKey s := by
  unfold PendKey
  rw [ht]
  cases hp : s.pending with
  | nil => exact absurd hp hne
  | cons x xs => simp

/-! ## Moves that keep the read state -/

/-- The fields `Inv` reads are unchanged. -/
def Same (s t : State) : Prop :=
  t.server = s.server ∧ t.read = s.read ∧ t.live = s.live ∧ t.stopRequests = s.stopRequests ∧
    PendKey t = PendKey s ∧ (t.pending = [] ↔ s.pending = [])

/-- A move other than the lower layer's either stops reading HTTP or keeps
what `Inv` reads (a client's new request keeps the oldest request). -/
def Calm (s t : State) : Prop :=
  t.server = s.server ∧ (Quiet t ∨ (t.read = s.read ∧ t.live = s.live ∧
    (s.server = true → t.stopRequests = s.stopRequests) ∧
    (s.server = false → s.pending ≠ [] → PendKey t = PendKey s)))

theorem same_refl (s : State) : Same s s := ⟨rfl, rfl, rfl, rfl, rfl, Iff.rfl⟩

theorem calm_of_same {s t : State} (h : Same s t) : Calm s t :=
  ⟨h.1, .inr ⟨h.2.1, h.2.2.1, fun _ => h.2.2.2.1, fun _ _ => h.2.2.2.2.1⟩⟩

theorem calm_of_quiet {s t : State} (hs : t.server = s.server) (hq : Quiet t) : Calm s t :=
  ⟨hs, .inl hq⟩

theorem calm_trans {s u t : State} (h1 : Same s u) (h2 : Calm u t) : Calm s t := by
  obtain ⟨hs1, hr1, hl1, hst1, hk1, hp1⟩ := h1
  obtain ⟨hs2, h2⟩ := h2
  refine ⟨hs2.trans hs1, ?_⟩
  rcases h2 with hq | ⟨hr2, hl2, hst2, hk2⟩
  · exact .inl hq
  · refine .inr ⟨hr2.trans hr1, hl2.trans hl1, fun h => (hst2 (hs1 ▸ h)).trans hst1, ?_⟩
    intro hc hne
    exact (hk2 (hs1 ▸ hc) (fun he => hne (hp1.mp he))).trans hk1

theorem same_update (s : State) (n : Nat) (f : Exchange → Exchange)
    (hf : ∀ e, (f e).request.method = e.request.method ∧ (f e).request.headers = e.request.headers) :
    Same s (update s n f) :=
  ⟨rfl, rfl, rfl, rfl, pendKey_update s n f hf, by simp [update]⟩

theorem sideIn_server {s : State} {w : Wire} (hinv : Inv s w) (hs : s.server = true) :
    w.sideIn s = some .request := by
  unfold Wire.sideIn
  split
  · unfold DecoderSide; rw [hs]; rfl
  · rename_i hne; exact hinv.sideS hs hne

/-- `Calm` moves keep the invariant. -/
theorem inv_calm {s t : State} {w : Wire} (hinv : Inv s w) (hc : Calm s t) : Inv t w := by
  obtain ⟨hs, hq | ⟨hr, hl, hst, hk⟩⟩ := hc
  · refine ⟨?_, ?_, ?_, ?_, fun h => hinv.sideS (hs ▸ h), ?_⟩
    · intro hl' _ hr'; rcases hq with h | h | h <;> simp_all
    · intro hl' hr'; rcases hq with h | h | h <;> simp_all
    · intro hl' rd hr'; rcases hq with h | h | h <;> simp_all
    · intro hl' _ hr'; rcases hq with h | h | h <;> simp_all
    · intro hl' _ hr'; rcases hq with h | h | h <;> rcases hr' with h' | ⟨_, h'⟩ <;> simp_all
  · refine ⟨?_, ?_, ?_, ?_, fun h => hinv.sideS (hs ▸ h), ?_⟩
    · intro hl' hsv hr'
      rw [hst (hs ▸ hsv)]
      exact hinv.stop (hl ▸ hl') (hs ▸ hsv) (hr ▸ hr')
    · intro hl' hr'
      rcases hinv.head (hl ▸ hl') (hr ▸ hr') with ⟨k, htk, hkd⟩ | hd
      · refine .inl ⟨k, htk, fun hk0 => ?_⟩
        rw [hkd hk0]
        cases hsv : s.server
        · symm
          refine decoderSide_eq hs (hk hsv ?_)
          intro hp
          have hne : w.taken ≠ [] := by
            rw [htk]; cases k with
            | zero => cases hk0
            | succ k => simp [Blanks]
          obtain ⟨m, fs, hw⟩ := hinv.sideC (hl ▸ hl') hsv (.inl (hr ▸ hr')) hne
          rw [hkd hk0] at hw
          unfold DecoderSide at hw
          rw [hsv, hp] at hw
          cases hw
        · unfold DecoderSide; rw [hs, hsv]; simp
      · exact .inr (hs ▸ hd)
    · intro hl' rd hr'
      rw [hs]; exact hinv.body (hl ▸ hl') rd (hr ▸ hr')
    · intro hl' hsv hr'
      exact hinv.paused (hl ▸ hl') (hs ▸ hsv) (hr ▸ hr')
    · intro hl' hsv hr'
      exact hinv.sideC (hl ▸ hl') (hs ▸ hsv) (hr ▸ hr')

/-! ## Facts about the helpers -/

theorem startResponse_calm (s : State) (e : Exchange) (rest : List Exchange) (r : Response)
    (kind : BodyKind) (hs : s.server = true) : Calm s (startResponse s e rest r kind) := by
  unfold startResponse
  dsimp only
  cases hcl : closesResponse e r kind
  · simp only [Bool.false_eq_true, ite_false, Bool.or_false]
    split
    · exact ⟨rfl, .inr ⟨rfl, rfl, fun _ => rfl, fun h => by rw [hs] at h; cases h⟩⟩
    · exact ⟨rfl, .inr ⟨rfl, rfl, fun _ => rfl, fun h => by rw [hs] at h; cases h⟩⟩
  · simp only [ite_true, Bool.or_true]
    split
    · exact calm_of_quiet (by rw [finishClosure_server]; rfl) (quiet_closing _)
    · exact calm_of_quiet rfl (.inl rfl)

theorem finishSending_calm (s : State) (w : Sending) (tr : List Field) :
    Calm s (finishSending s w tr) := by
  have hsent : Same s (emit (active (if s.server then s else update s w.exchange.number (fun e =>
      { e with received := true, request := { e.request with trailers := tr } }))) [.finish tr]) := by
    split
    · exact same_refl s
    · exact same_update s _ _ (fun _ => ⟨rfl, rfl⟩)
  unfold finishSending
  dsimp only
  split
  · exact calm_of_quiet (by rw [finishClosure_server]; exact hsent.1) (quiet_closing _)
  · split
    · exact calm_of_quiet hsent.1 (quiet_handOver _ _)
    · exact calm_trans hsent (calm_of_same ⟨rfl, rfl, rfl, rfl, rfl, Iff.rfl⟩)

theorem sendContent_calm (s : State) (w : Sending) (data : Bytes) :
    Calm s (sendContent s w data) := by
  have hnext : Same s (emit (active { (if s.server then s else update s w.exchange.number (fun e =>
      { e with request := { e.request with content := e.request.content ++ data } })) with
      write := .body { w with count := w.count + data.length, waiting := none } }) [.data data]) := by
    split
    · exact ⟨rfl, rfl, rfl, rfl, rfl, Iff.rfl⟩
    · have := same_update s w.exchange.number (fun e =>
        { e with request := { e.request with content := e.request.content ++ data } })
        (fun _ => ⟨rfl, rfl⟩)
      exact ⟨this.1, this.2.1, this.2.2.1, this.2.2.2.1, this.2.2.2.2.1, this.2.2.2.2.2⟩
  unfold sendContent
  dsimp only
  split
  · split
    · exact calm_trans hnext (finishSending_calm _ _ _)
    · exact calm_of_same hnext
  · exact calm_of_same hnext

theorem tick_same (s : State) (n : Nat) : Same s (tick s n) := by
  unfold tick
  dsimp only
  split
  · split
    · split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, Iff.rfl⟩
    · exact ⟨rfl, rfl, rfl, rfl, rfl, Iff.rfl⟩
  · exact ⟨rfl, rfl, rfl, rfl, rfl, Iff.rfl⟩

theorem abandonResponse_same (s : State) : Same s (abandonResponse s) := by
  unfold abandonResponse
  split
  · exact same_refl s
  · split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, Iff.rfl⟩

theorem quiet_closingOf (s : State) :
    (finishClosure (halfClose (abandonResponse s))).server = s.server ∧
      Quiet (finishClosure (halfClose (abandonResponse s))) :=
  ⟨by rw [finishClosure_server, halfClose_server]; exact (abandonResponse_same s).1, quiet_closing _⟩

theorem beginRequest_calm (cfg : Config) (s : State) (r : Request) (kind : BodyKind)
    (wait automatic : Bool) (hs : s.server = false) :
    Calm s (beginRequest cfg s r kind wait automatic) := by
  refine ⟨rfl, .inr ⟨rfl, rfl, ?_, ?_⟩⟩
  · intro h; rw [hs] at h; cases h
  · intro _ hne; exact pendKey_append s _ _ rfl hne

/-! ## Moves other than the lower layer's -/

theorem inv_serverFinal {s : State} {w : Wire} {e : Exchange} {rest : List Exchange} {r : Response}
    {kind : BodyKind} (hinv : Inv s w) (hs : s.server = true) :
    Inv (startResponse (if (decide (s.read = .paused) && decide (e.request.method = bytes "CONNECT")) = true then
        { s with read := if s.stopRequests then .discard else .head } else s) e rest r kind) w := by
  by_cases hc : (decide (s.read = .paused) && decide (e.request.method = bytes "CONNECT")) = true
  · rw [ite_eq_left hc]
    have hcalm := startResponse_calm { s with read := if s.stopRequests then .discard else .head }
      e rest r kind hs
    revert hcalm
    generalize startResponse { s with read := if s.stopRequests then .discard else .head } e rest r kind = t
    intro hcalm
    obtain ⟨hsv, hq | ⟨hr, hl, hst, _⟩⟩ := hcalm
    dsimp only at hsv
    · exact inv_calm hinv ⟨hsv, .inl hq⟩
    · cases hsr : s.stopRequests
      · rw [hsr] at hr
        simp only [Bool.false_eq_true, ite_false] at hr
        refine ⟨?_, ?_, ?_, ?_, fun h => hinv.sideS (hsv ▸ h), ?_⟩
        · intro _ _ _; rw [hst hs]; exact hsr
        · intro hl' _
          rcases hinv.paused (hl ▸ hl') hs (by simp at hc; exact hc.1) with h | h
          · exact .inl ⟨0, h, fun h0 => absurd h0 (Nat.lt_irrefl 0)⟩
          · exact .inr (by rw [hsv]; simpa [hs] using h)
        · intro _ rd h; rw [hr] at h; cases h
        · intro _ _ h; rw [hr] at h; cases h
        · intro _ h; rw [hsv] at h; simp [hs] at h
      · rw [hsr] at hr
        simp only [ite_true] at hr
        exact inv_calm hinv ⟨hsv, .inl (.inl hr)⟩
  · rw [ite_eq_right hc]
    exact inv_calm hinv (startResponse_calm s _ rest r kind hs)

theorem inv_other {cfg : Config} {facts : ApplicationFacts} {s t : State} {w : Wire} {i : Input}
    {o : Observation} (hinv : Inv s w) (hfb : fromBelow i = false)
    (ht : Transition cfg facts s i o t) : Inv t w := by
  cases ht with
  | drainTransport => exact inv_calm hinv (calm_of_same ⟨rfl, rfl, rfl, rfl, rfl, Iff.rfl⟩)
  | drainUser => exact inv_calm hinv (calm_of_same ⟨rfl, rfl, rfl, rfl, rfl, Iff.rfl⟩)
  | move _ _ hl hm =>
    cases hm with
    | process e hs _ _ =>
      exact inv_calm hinv (calm_of_same (same_update s _ _ (fun _ => ⟨rfl, rfl⟩)))
    | processed e hs _ _ =>
      exact inv_calm hinv (calm_of_same (same_update s _ _ (fun _ => ⟨rfl, rfl⟩)))
    | clientRequest r kind wait hc =>
      exact inv_calm hinv (beginRequest_calm cfg s r kind wait false hc.1)
    | clientRetry previous recovery r kind wait _ _ _ _ hc =>
      exact inv_calm hinv (beginRequest_calm cfg _ r kind wait true hc.1)
    | serverInterim e rest r drain hs _ _ _ _ _ _ _ =>
      dsimp only
      split
      · exact inv_calm hinv (calm_of_quiet (by rw [finishClosure_server]; rfl) (quiet_closing _))
      · exact inv_calm hinv (calm_of_same (same_update s _ _ (fun _ => ⟨rfl, rfl⟩)))
    | continueNow e rest hs _ _ _ _ =>
      exact inv_calm hinv (calm_of_same (same_update s _ _ (fun _ => ⟨rfl, rfl⟩)))
    | serverFinal e rest r kind drain hs _ _ _ _ _ _ _ _ =>
      dsimp only
      exact inv_serverFinal hinv hs
    | serverUpgrade e rest r drain hs _ _ _ _ _ =>
      exact inv_calm hinv (calm_of_quiet rfl (quiet_handOver _ _))
    | serverTunnel e rest r kind drain hs _ _ _ _ _ _ _ _ =>
      exact inv_calm hinv (calm_of_quiet rfl (quiet_handOver _ _))
    | sendData w' data _ _ _ => exact inv_calm hinv (sendContent_calm _ _ _)
    | sendEnd w' tr _ _ _ => exact inv_calm hinv (finishSending_calm _ _ _)
    | sendCloseDelimitedEnd w' _ _ _ =>
      exact inv_calm hinv (calm_of_quiet (by rw [finishClosure_server]; rfl) (quiet_closing _))
    | applicationClose _ =>
      exact inv_calm hinv (calm_of_quiet (quiet_closingOf s).1 (quiet_closingOf s).2)
    | timeout _ _ _ =>
      exact inv_calm hinv (calm_of_quiet (quiet_closingOf s).1 (quiet_closingOf s).2)
    | time n => exact inv_calm hinv (calm_of_same (tick_same s n))
    | finishServer _ _ _ _ =>
      exact inv_calm hinv (calm_of_quiet (by rw [finishClosure_server]; rfl) (quiet_closing _))
    | finishTransport _ =>
      exact inv_calm hinv (calm_of_quiet (close_server s) (quiet_close s))
    | transportFailed =>
      refine inv_calm hinv (calm_of_quiet ?_ (quiet_close _))
      rw [close_server]; exact (abandonResponse_same s).1
    | sendError e rest reason status hs _ _ _ =>
      exact inv_calm hinv (startResponse_calm _ _ _ _ _ hs)
    | serverHead => simp [fromBelow] at hfb
    | serverBlank => simp [fromBelow] at hfb
    | serverRejected => simp [fromBelow] at hfb
    | serverRejectedFramed => simp [fromBelow] at hfb
    | receiveData => simp [fromBelow] at hfb
    | receiveEnd => simp [fromBelow] at hfb
    | receiveEndSelected => simp [fromBelow] at hfb
    | bodyFailure => simp [fromBelow] at hfb
    | serverEof => simp [fromBelow] at hfb
    | serverPartialError => simp [fromBelow] at hfb
    | bodyEof => simp [fromBelow] at hfb
    | serverBodyEofWithoutError => simp [fromBelow] at hfb
    | closeBodyEof => simp [fromBelow] at hfb
    | closeBodyBroken => simp [fromBelow] at hfb
    | discard => simp [fromBelow] at hfb
    | discardEof => simp [fromBelow] at hfb
    | pausedEof => simp [fromBelow] at hfb
    | clientInterim => simp [fromBelow] at hfb
    | clientFinal => simp [fromBelow] at hfb
    | clientUpgrade => simp [fromBelow] at hfb
    | clientInvalidUpgrade => simp [fromBelow] at hfb
    | clientTunnel => simp [fromBelow] at hfb
    | clientRejected => simp [fromBelow] at hfb
    | clientEof => simp [fromBelow] at hfb
    | clientBlank => simp [fromBelow] at hfb
    | extra => simp [fromBelow] at hfb


/-! ## Facts about the lower layer's moves -/

theorem afterRequest_cases (e : Exchange) : afterRequest e = .discard ∨ afterRequest e = .paused ∨
    (afterRequest e = .head ∧ e.mustClose = false ∧ option e.request.headers "close" = false) := by
  unfold afterRequest
  split
  · exact .inl rfl
  · rename_i h
    split
    · exact .inr (.inl rfl)
    · simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at h
      exact .inr (.inr ⟨rfl, h.1, h.2⟩)

theorem stopBody_server (s : State) : (stopBody s).server = s.server := by
  unfold stopBody; dsimp only; split <;> rfl
theorem stopBody_read (s : State) : (stopBody s).read = s.read := by
  unfold stopBody; dsimp only; split <;> rfl
theorem stopBody_live (s : State) : (stopBody s).live = s.live := by
  unfold stopBody; dsimp only; split <;> rfl

theorem next_motive {P : ReadState → Prop} (srv stop c ca : Bool) (e' : Exchange)
    (h1 : P .discard) (h2 : P .ended) (h3 : srv = true → stop = false → P .head)
    (h4 : srv = false → P .head) (h5 : P .paused) :
    P (if srv = true then (if stop = true then .discard else if c = true then .head else afterRequest e')
      else (if ca = true then .ended else .head)) := by
  cases srv <;> cases stop <;> cases c <;> cases ca <;> simp only [Bool.false_eq_true, ite_false,
    ite_true] <;> first
    | exact h1 | exact h2 | exact h3 rfl rfl | exact h4 rfl
    | (rcases afterRequest_cases e' with h | h | ⟨h, _⟩ <;> rw [h]
       · exact h1
       · exact h5
       · exact h3 rfl rfl)

theorem finishReceive_facts (s : State) (rd : Receiving) (tr : List Field) :
    (finishReceive s rd tr).server = s.server ∧
    ((finishReceive s rd tr).live = false ∨
      ((finishReceive s rd tr).read = .discard ∨ (finishReceive s rd tr).read = .ended ∨
       ((finishReceive s rd tr).read = .head ∧
         (s.server = true → (finishReceive s rd tr).stopRequests = false)) ∨
       (finishReceive s rd tr).read = .paused)) := by
  unfold finishReceive
  dsimp only
  split
  · exact ⟨close_server _, .inl (close_live _)⟩
  · refine ⟨rfl, .inr ?_⟩
    simp only [emit_read, emit_stopRequests, update_server, update_stopRequests]
    refine next_motive (P := fun x => x = .discard ∨ x = .ended ∨
      (x = .head ∧ (s.server = true → s.stopRequests = false)) ∨ x = .paused)
      s.server s.stopRequests _ rd.closeAfter _ (.inl rfl) (.inr (.inl rfl)) ?_ ?_ (.inr (.inr (.inr rfl)))
    · intro _ hst; exact .inr (.inr (.inl ⟨rfl, fun _ => hst⟩))
    · intro hsv; exact .inr (.inr (.inl ⟨rfl, fun h => by rw [hsv] at h; cases h⟩))

theorem finishReceive_quiet {s : State} {rd : Receiving} {tr : List Field} :
    Quiet (finishReceive s rd tr) ∨
     ((finishReceive s rd tr).read = .head ∧
       (s.server = true → (finishReceive s rd tr).stopRequests = false)) ∨
     (finishReceive s rd tr).read = .paused := by
  rcases (finishReceive_facts s rd tr).2 with h | h | h | h | h
  · exact .inl (.inr (.inr h))
  · exact .inl (.inl h)
  · exact .inl (.inr (.inl h))
  · exact .inr (.inl h)
  · exact .inr (.inr h)

theorem failBody_facts (s : State) (rd : Receiving) (x : Error) (st : Nat) :
    (failBody s rd x st).server = s.server ∧ Quiet (failBody s rd x st) := by
  unfold failBody
  split
  · exact ⟨rfl, .inl rfl⟩
  · exact ⟨by rw [close_server]; rfl, quiet_close _⟩

theorem ite_stopBody_server (b : Bool) (u : State) :
    (if b = true then stopBody u else u).server = u.server := by
  split
  · exact stopBody_server u
  · rfl

theorem receiveResponse_shape (cfg : Config) (s : State) (e : Exchange) (rest : List Exchange)
    (r : Response) (kind : BodyKind) (persist : Bool) :
    (emptyBody kind = true → ∃ u rd, receiveResponse cfg s e rest r kind persist =
      finishReceive u rd [] ∧ u.server = s.server) ∧
    (emptyBody kind = false → (receiveResponse cfg s e rest r kind persist).server = s.server ∧
      ∃ rd, (receiveResponse cfg s e rest r kind persist).read = .body rd ∧
        rd.kind = kind ∧ rd.count = 0) := by
  unfold receiveResponse
  dsimp only
  split
  · rename_i he
    exact ⟨fun _ => ⟨_, _, rfl, by rw [emit_server, ite_stopBody_server]; rfl⟩,
      fun h => by rw [he] at h; cases h⟩
  · rename_i he
    exact ⟨fun h => absurd h he, fun _ => ⟨by rw [emit_server, ite_stopBody_server]; rfl,
      _, rfl, rfl, rfl⟩⟩

theorem receiveInterim_fields (cfg : Config) (s : State) (e : Exchange) (r : Response) (d : Bool) :
    (receiveInterim cfg s e r d).server = s.server ∧ (receiveInterim cfg s e r d).read = s.read ∧
      (receiveInterim cfg s e r d).live = s.live := by
  unfold receiveInterim
  dsimp only
  split
  · split
    · split <;> exact ⟨rfl, rfl, rfl⟩
    · exact ⟨rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl⟩

theorem acceptUpgrade_facts (s : State) (h : Handoff) :
    (acceptUpgrade s h).server = s.server ∧
      (Quiet (acceptUpgrade s h) ∨ (acceptUpgrade s h).read = .paused) := by
  unfold acceptUpgrade
  dsimp only
  split
  · exact ⟨rfl, .inl (quiet_handOver _ _)⟩
  · exact ⟨rfl, .inr rfl⟩

/-! ## The lower layer's moves keep the invariant -/

/-- The wire after the lower layer gives `i`. -/
def lowered (w : Wire) (s : State) (i : Input) : Wire :=
  { w with side := w.sideIn s, taken := w.taken ++ [i] }

theorem inv_quiet' {s t : State} {w : Wire} {i : Input} (hinv : Inv s w)
    (hs : t.server = s.server) (hq : Quiet t) : Inv t (lowered w s i) := by
  refine ⟨?_, ?_, ?_, ?_, fun h _ => sideIn_server hinv (hs ▸ h), ?_⟩
  · intro hl' _ hr'; rcases hq with h | h | h <;> simp_all
  · intro hl' hr'; rcases hq with h | h | h <;> simp_all
  · intro hl' rd hr'; rcases hq with h | h | h <;> simp_all
  · intro hl' _ hr'; rcases hq with h | h | h <;> simp_all
  · intro hl' _ hr'; rcases hq with h | h | h <;> rcases hr' with h' | ⟨_, h'⟩ <;> simp_all

theorem inv_head' {s t : State} {w : Wire} {i : Input} (hinv : Inv s w)
    (hs : t.server = s.server) (hr : t.read = .head)
    (hstop : t.live = true → t.server = true → t.stopRequests = false)
    (hpos : (∃ k, (lowered w s i).taken = Blanks k ∧ (0 < k → (lowered w s i).side = DecoderSide t)) ∨
      Done t.server (lowered w s i).taken)
    (hside : t.server = false → ∃ m fs, (lowered w s i).side = some (.response m fs)) :
    Inv t (lowered w s i) :=
  ⟨fun hl hsv _ => hstop hl hsv, fun _ _ => hpos, fun _ rd h => (by rw [hr] at h; cases h),
    fun _ _ h => (by rw [hr] at h; cases h), fun h _ => sideIn_server hinv (hs ▸ h),
    fun _ h _ _ => hside h⟩

theorem inv_body' {s t : State} {w : Wire} {i : Input} {rd : Receiving} (hinv : Inv s w)
    (hs : t.server = s.server) (hr : t.read = .body rd) (hib : InBody t.server (lowered w s i).taken rd)
    (hside : t.server = false → ∃ m fs, (lowered w s i).side = some (.response m fs)) :
    Inv t (lowered w s i) :=
  ⟨fun _ _ h => (by rw [hr] at h; cases h), fun _ h => (by rw [hr] at h; cases h),
    fun _ rd' h => (by rw [hr] at h; cases h; exact hib), fun _ _ h => (by rw [hr] at h; cases h),
    fun h _ => sideIn_server hinv (hs ▸ h), fun _ h _ _ => hside h⟩

theorem inv_paused' {s t : State} {w : Wire} {i : Input} (hinv : Inv s w)
    (hs : t.server = s.server) (hr : t.read = .paused)
    (hd : t.server = true → Done true (lowered w s i).taken) : Inv t (lowered w s i) :=
  ⟨fun _ _ h => (by rw [hr] at h; cases h), fun _ h => (by rw [hr] at h; cases h),
    fun _ _ h => (by rw [hr] at h; cases h), fun _ h _ => .inr (hd h),
    fun h _ => sideIn_server hinv (hs ▸ h),
    fun _ _ h _ => (by rcases h with h | ⟨_, h⟩ <;> rw [hr] at h <;> cases h)⟩

theorem sideC_lowered {s : State} {w : Wire} {i : Input} (hinv : Inv s w) (hl : s.live = true)
    (hs : s.server = false) (hr : s.read = .head ∨ ∃ rd, s.read = .body rd) (hne : w.taken ≠ []) :
    ∃ m fs, (lowered w s i).side = some (.response m fs) := by
  obtain ⟨m, fs, h⟩ := hinv.sideC hl hs hr hne
  exact ⟨m, fs, by unfold lowered; dsimp only; rw [sideIn_of_ne hne, h]⟩

theorem done_not_blanks {server : Bool} {k : Nat} (h : Done server (Blanks k)) : False := by
  obtain ⟨k', hd, _, hhd, ⟨he, _⟩ | ⟨_, _, he⟩⟩ := h <;>
  · have : hd ∈ Blanks k := by rw [he]; simp
    simp [Blanks] at this
    exact headIn_ne_blank hhd this.2

theorem blanks_inj {a b : Nat} (h : Blanks a = Blanks b) : a = b := by
  have := congrArg List.length h
  simpa [Blanks] using this

theorem lowered_taken (w : Wire) (s : State) (i : Input) :
    (lowered w s i).taken = w.taken ++ [i] := rfl

theorem lowered_side (w : Wire) (s : State) (i : Input) :
    (lowered w s i).side = w.sideIn s := rfl

theorem done_head {server : Bool} {k : Nat} {hd : Input} {kind : BodyKind} {taken : List Input}
    (ht : taken = Blanks k) (hhd : HeadIn server hd kind) (ho : headOnly kind = true) :
    Done server (taken ++ [hd]) :=
  ⟨k, hd, kind, hhd, .inl ⟨by rw [ht], ho⟩⟩

theorem inBody_head {server : Bool} {k : Nat} {hd : Input} {rd : Receiving} {taken : List Input}
    (ht : taken = Blanks k) (hhd : HeadIn server hd rd.kind) (hc : rd.count = 0)
    (ho : headOnly rd.kind = false) (hcd : server = true → closeDelimited rd.kind = false) :
    InBody server (taken ++ [hd]) rd :=
  ⟨k, hd, [], hhd, by rw [ht]; simp, by rw [hc]; rfl, ho, hcd⟩

theorem emptyBody_false_headOnly {k : BodyKind} (he : emptyBody k = false) (h1 : k ≠ .tunnel)
    (h2 : k ≠ .switched) : headOnly k = false := by
  cases hh : headOnly k
  · rfl
  · rw [emptyBody_of_headOnly k hh h1 h2] at he; cases he


theorem startResponse_server (s : State) (e : Exchange) (rest : List Exchange) (r : Response)
    (kind : BodyKind) : (startResponse s e rest r kind).server = s.server := by
  unfold startResponse
  dsimp only
  split
  · split
    · exact finishClosure_server _
    · rfl
  · rfl

theorem receiveResponse_server (cfg : Config) (s : State) (e : Exchange) (rest : List Exchange)
    (r : Response) (kind : BodyKind) (persist : Bool) :
    (receiveResponse cfg s e rest r kind persist).server = s.server := by
  cases he : emptyBody kind
  · exact ((receiveResponse_shape cfg s e rest r kind persist).2 he).1
  · obtain ⟨u, rd, h, hu⟩ := (receiveResponse_shape cfg s e rest r kind persist).1 he
    rw [h, (finishReceive_facts _ _ _).1, hu]

/-- No move changes which side the engine is. -/
theorem move_server {cfg : Config} {facts : ApplicationFacts} {s t : State} {i : Input}
    (hm : Move cfg facts s i t) : t.server = s.server := by
  cases hm
  case serverHead => rfl
  case serverBlank => rfl
  case serverRejected => rfl
  case serverRejectedFramed => rfl
  case process => rfl
  case processed => rfl
  case receiveData => rfl
  case receiveEnd => exact (finishReceive_facts _ _ _).1
  case receiveEndSelected => exact (finishReceive_facts _ _ _).1
  case bodyFailure => exact (failBody_facts _ _ _ _).1
  case serverEof => rfl
  case serverPartialError => rfl
  case bodyEof => exact (failBody_facts _ _ _ _).1
  case serverBodyEofWithoutError => rfl
  case closeBodyEof => exact close_server _
  case closeBodyBroken => exact (failBody_facts _ _ _ _).1
  case discard => rfl
  case discardEof => exact finishClosure_server _
  case pausedEof => rfl
  case clientRequest => rfl
  case clientRetry => rfl
  case clientInterim e' rest' r' display' _ _ _ _ _ =>
    dsimp only
    split
    · rw [close_server]; exact (receiveInterim_fields cfg s e' r' display').1
    · exact (receiveInterim_fields cfg s e' r' display').1
  case clientFinal => exact receiveResponse_server _ _ _ _ _ _ _
  case clientUpgrade => exact (acceptUpgrade_facts _ _).1
  case clientInvalidUpgrade => exact close_server _
  case clientTunnel => rfl
  case clientRejected => exact close_server _
  case clientEof => exact close_server _
  case clientBlank => rfl
  case extra => exact close_server _
  case serverInterim =>
    dsimp only
    split
    · exact finishClosure_server _
    · rfl
  case continueNow => rfl
  case serverFinal =>
    dsimp only
    rw [startResponse_server]
    rw [apply_ite State.server]
    simp
  case serverUpgrade => rfl
  case serverTunnel => rfl
  case sendData => exact (sendContent_calm _ _ _).1
  case sendEnd => exact (finishSending_calm _ _ _).1
  case sendCloseDelimitedEnd => exact finishClosure_server _
  case applicationClose => exact (quiet_closingOf _).1
  case timeout => exact (quiet_closingOf _).1
  case time => exact (tick_same _ _).1
  case finishServer => exact finishClosure_server _
  case finishTransport => exact close_server _
  case transportFailed => rw [close_server]; exact (abandonResponse_same _).1
  case sendError => exact startResponse_server _ _ _ _ _

theorem transition_server {cfg : Config} {facts : ApplicationFacts} {s t : State} {i : Input}
    {o : Observation} (ht : Transition cfg facts s i o t) : t.server = s.server := by
  cases ht with
  | move _ _ _ hm => exact move_server hm
  | drainTransport => rfl
  | drainUser => rfl

/-- The end of the stream stops HTTP reading in every state. -/
theorem move_eof_quiet {cfg : Config} {facts : ApplicationFacts} {s t : State} {c l : Bool}
    (hm : Move cfg facts s (.eof c l) t) : Quiet t := by
  cases hm <;> first
    | exact .inr (.inl rfl)
    | exact quiet_close _
    | exact (failBody_facts _ _ _ _).2
    | exact quiet_finishClosure (.inr (.inl rfl))

theorem move_extra_quiet {cfg : Config} {facts : ApplicationFacts} {s t : State} {d : Bytes}
    (hm : Move cfg facts s (.extra d) t) : Quiet t := by
  cases hm; exact quiet_close _

theorem move_rejectedHead_quiet {cfg : Config} {facts : ApplicationFacts} {s t : State}
    {x : Error} {m : Bytes} (hm : Move cfg facts s (.rejectedHead x m) t) : Quiet t := by
  cases hm
  · exact .inl rfl
  · exact quiet_close _

theorem move_brokenBody_quiet {cfg : Config} {facts : ApplicationFacts} {s t : State}
    {x : Error} (hm : Move cfg facts s (.brokenBody x) t) : Quiet t := by
  cases hm; exact (failBody_facts _ _ _ _).2

/-- The state after a rejected request whose head frames its body (`Move.serverRejectedFramed`). -/
def framedState (s : State) (e : Exchange) (kind : BodyKind) : State :=
  { s with
    pending := s.pending ++ [e]
    nextNumber := s.nextNumber + 1
    read := if emptyBody kind then afterRequest e else .body { exchange := e, kind, discardContent := true }
    processLimit := if e.mustClose then some e.number else s.processLimit
    stopRequests := e.mustClose }

/-- A rejected request whose head frames its body: drained as a body, or
complete with its head (RFC 9112 9.3). -/
theorem inv_framed {s : State} {w : Wire} {r : Request} {kind : BodyKind} {x : Error} {k : Nat}
    (hinv : Inv s w) (hs : s.server = true) (htk : w.taken = Blanks k) (hk : ReqKind kind)
    (e' : Exchange) :
    Inv (framedState s e' kind) (lowered w s (.rejectedRequest r kind x)) := by
  cases he : emptyBody kind
  · refine inv_body' (rd := { exchange := e', kind, discardContent := true }) hinv rfl
      (by simp [framedState, he]) ?_ (fun h => by simp [framedState, hs] at h)
    simp only [framedState, hs]
    exact inBody_head (rd := { exchange := e', kind, discardContent := true }) htk rfl rfl
      (by rw [reqKind_headOnly hk]; exact he) (fun _ => hk.2.2)
  · have hdone : Done true (lowered w s (.rejectedRequest r kind x)).taken := by
      rw [lowered_taken]
      exact done_head htk rfl (by rw [reqKind_headOnly hk]; exact he)
    rcases afterRequest_cases e' with h | h | ⟨h, hmc, _⟩
    · exact inv_quiet' hinv rfl (.inl (by simp [framedState, he, h]))
    · exact inv_paused' hinv rfl (by simp [framedState, he, h]) (fun _ => hdone)
    · exact inv_head' hinv rfl (by simp [framedState, he, h]) (fun _ _ => hmc) (.inr (by simp only [framedState, hs]; exact hdone))
        (fun h => by simp [framedState, hs] at h)

/-- A final response head: a body to read, or a complete message. -/
theorem inv_clientFinal {cfg : Config} {s : State} {w : Wire} {r : Response} {kind : BodyKind}
    {k : Nat} (hinv : Inv s w) (hs : s.server = false) (htk : w.taken = Blanks k)
    {m : Bytes} {fs : List Field} (hsi : w.sideIn s = some (.response m fs))
    (e' : Exchange) (rest' : List Exchange) (persist : Bool)
    (hk1 : kind ≠ .tunnel) (hk2 : kind ≠ .switched) :
    Inv (receiveResponse cfg s e' rest' r kind persist) (lowered w s (.responseHead r kind)) := by
  have hside : ∀ t : State, t.server = false →
      ∃ m fs, (lowered w s (.responseHead r kind)).side = some (.response m fs) :=
    fun _ _ => ⟨_, _, by rw [lowered_side]; exact hsi⟩
  cases he : emptyBody kind
  · obtain ⟨hs', rd, hrd, hkd, hcount⟩ :=
      (receiveResponse_shape cfg s e' rest' r kind persist).2 he
    refine inv_body' hinv hs' hrd ?_ (hside _)
    rw [hs', hs]
    refine inBody_head htk (by rw [hkd]; rfl) hcount ?_ (fun h => by cases h)
    rw [hkd]; exact emptyBody_false_headOnly he hk1 hk2
  · obtain ⟨u, rd, heq, hu⟩ := (receiveResponse_shape cfg s e' rest' r kind persist).1 he
    rw [heq]
    have hsv : (finishReceive u rd []).server = s.server := by
      rw [(finishReceive_facts _ _ _).1, hu]
    have hts : (finishReceive u rd []).server = false := hsv.trans hs
    rcases finishReceive_quiet (s := u) (rd := rd) (tr := []) with hq | ⟨hrd, _⟩ | hrd
    · exact inv_quiet' hinv hsv hq
    · refine inv_head' hinv hsv hrd (fun _ h => by rw [hts] at h; cases h) (.inr ?_) (hside _)
      rw [hts, lowered_taken]
      exact done_head htk rfl (headOnly_of_emptyBody kind he)
    · exact inv_paused' hinv hsv hrd (fun h => by rw [hts] at h; cases h)

/-- The lower layer's moves keep the invariant. -/
theorem inv_lower {cfg : Config} {facts : ApplicationFacts} {s t : State} {w : Wire} {i : Input}
    {o : Observation} (hinv : Inv s w) (hn : Next s w i) (ht : Transition cfg facts s i o t) :
    Inv t (lowered w s i) := by
  cases ht with
  | drainTransport => cases hn
  | drainUser => cases hn
  | move _ _ hl hm =>
  have hsv := move_server hm
  cases hn with
  | eofHead c l hr => exact inv_quiet' hinv hsv (move_eof_quiet hm)
  | eofBody rd c hr => exact inv_quiet' hinv hsv (move_eof_quiet hm)
  | discardEof c l hr => exact inv_quiet' hinv hsv (move_eof_quiet hm)
  | pausedEof c l hr => exact inv_quiet' hinv hsv (move_eof_quiet hm)
  | extra d _ _ _ => exact inv_quiet' hinv hsv (move_extra_quiet hm)
  | serverRejected x m _ _ => exact inv_quiet' hinv hsv (move_rejectedHead_quiet hm)
  | clientRejected e rest x m _ _ _ => exact inv_quiet' hinv hsv (move_rejectedHead_quiet hm)
  | broken rd x _ => exact inv_quiet' hinv hsv (move_brokenBody_quiet hm)
  | blank hr htk hsc =>
    obtain ⟨k, htk⟩ := htk
    have ht' : t = active s := by cases hm <;> rfl
    subst ht'
    refine inv_head' hinv rfl hr (fun _ hs => hinv.stop hl hs hr) (.inl ⟨k + 1, ?_, fun _ => ?_⟩) ?_
    · rw [lowered_taken, htk]; simp [Blanks, List.replicate_succ']
    · rw [lowered_side]
      show w.sideIn s = DecoderSide s
      unfold Wire.sideIn
      split
      · rfl
      · rename_i hne
        rcases hinv.head hl hr with ⟨k', htk', hkd⟩ | hd
        · refine hkd (Nat.pos_of_ne_zero ?_)
          rintro rfl; exact hne htk'
        · rw [htk] at hd; exact (done_not_blanks hd).elim
    · intro hs; obtain ⟨m, fs, h⟩ := hsc hs; exact ⟨m, fs, by rw [lowered_side]; exact h⟩
  | requestHead r kind hs hr htk hc htr hk =>
    obtain ⟨k, htk⟩ := htk
    cases hm with
    | serverHead =>
      rename_i persist _ _ hstop _ _ _ _ _ _
      have hts : (receiveRequest s r kind persist).server = true := hs
      have hcd : closeDelimited kind = false := hk.2.2
      cases he : emptyBody kind
      · have hread : (receiveRequest s r kind persist).read =
            .body { exchange := exchange s r kind persist, kind } := by
          simp [receiveRequest, he]
        refine inv_body' hinv rfl hread ?_ (fun h => by rw [hts] at h; cases h)
        rw [hts]
        exact inBody_head htk rfl rfl (by rw [reqKind_headOnly hk]; exact he) (fun _ => hcd)
      · have hread : (receiveRequest s r kind persist).read = afterRequest (exchange s r kind persist) := by
          simp [receiveRequest, he]
        have hdone : Done (receiveRequest s r kind persist).server
            (lowered w s (.requestHead r kind)).taken := by
          rw [hts, lowered_taken]
          exact done_head htk rfl (by rw [reqKind_headOnly hk]; exact he)
        rcases afterRequest_cases (exchange s r kind persist) with h | h | ⟨h, hmc, hcl⟩
        · exact inv_quiet' hinv hsv (.inl (hread.trans h))
        · exact inv_paused' hinv hsv (hread.trans h) (fun _ => hts ▸ hdone)
        · refine inv_head' hinv hsv (hread.trans h) (fun _ _ => ?_) (.inr hdone)
            (fun h => by rw [hts] at h; cases h)
          simp only [receiveRequest, emit_stopRequests, active_stopRequests]
          have hcl' : option r.headers "close" = false := hcl
          rw [hstop, hmc, hcl']
          rfl
  | rejectedRequest r kind x hs hr htk hk =>
    obtain ⟨k, htk⟩ := htk
    cases hm with
    | serverRejectedFramed =>
      exact inv_framed hinv hs htk hk _
  | responseHead e rest r kind hs hr htk hp hsi hc htr hk =>
    obtain ⟨k, htk⟩ := htk
    have hside : t.server = false → ∃ m fs, (lowered w s (.responseHead r kind)).side =
        some (.response m fs) := fun _ => ⟨_, _, by rw [lowered_side]; exact hsi⟩
    have hts : t.server = false := hsv.trans hs
    cases hm with
    | clientInterim =>
      rename_i e' rest' display _ _ _ _ _
      dsimp only
      split
      · exact inv_quiet' hinv (by rw [close_server]; exact (receiveInterim_fields cfg s e' r display).1)
          (quiet_close _)
      · obtain ⟨h1, h2, _⟩ := receiveInterim_fields cfg s e' r display
        refine inv_head' hinv h1 (h2.trans hr) (fun _ h => by rw [h1, hs] at h; cases h)
          (.inr ?_) (fun _ => ⟨_, _, by rw [lowered_side]; exact hsi⟩)
        rw [h1, hs, lowered_taken]
        exact done_head htk rfl rfl
    | clientFinal =>
      exact inv_clientFinal hinv hs htk hsi _ _ _ ‹_› ‹_›
    | clientUpgrade =>
      rcases (acceptUpgrade_facts _ _).2 with hq | hrd
      · exact inv_quiet' hinv hsv hq
      · exact inv_paused' hinv hsv hrd (fun h => by rw [hts] at h; cases h)
    | clientInvalidUpgrade => exact inv_quiet' hinv hsv (quiet_close _)
    | clientTunnel => exact inv_quiet' hinv hsv (quiet_handOver _ _)
  | content rd d hr hcan hib =>
    cases hm with
    | receiveData =>
      rename_i rd' hr' _
      rw [hr] at hr'; cases hr'
      refine inv_body' hinv hsv rfl (by rw [hsv]; exact hib) ?_
      intro hs
      exact sideC_lowered hinv hl (hsv ▸ hs) (.inr ⟨rd, hr⟩) (by
        obtain ⟨k, hd, _, _, htk, _⟩ := hinv.body hl rd hr; rw [htk]; simp)
    | discard =>
      rename_i hr'
      rw [hr] at hr'; cases hr'
  | endBody rd tr hr hcan hdone =>
    have hne : w.taken ≠ [] := by
      obtain ⟨k, hd, _, _, htk, _⟩ := hinv.body hl rd hr; rw [htk]; simp
    have hsd : t.server = false → ∃ m fs, (lowered w s (.endBody tr)).side = some (.response m fs) :=
      fun h => sideC_lowered hinv hl (hsv ▸ h) (.inr ⟨rd, hr⟩) hne
    have key : ∀ (rd' : Receiving) (kept : List Field), t = finishReceive (active s) rd' kept →
        Inv t (lowered w s (.endBody tr)) := by
      intro rd' kept hte
      subst hte
      rcases finishReceive_quiet (s := active s) (rd := rd') (tr := kept) with hq | ⟨hrd, hst⟩ | hrd
      · exact inv_quiet' hinv hsv hq
      · exact inv_head' hinv hsv hrd (fun _ h => hst (by show s.server = true; rw [← hsv]; exact h))
          (.inr (by rw [hsv]; exact hdone)) hsd
      · exact inv_paused' hinv hsv hrd (fun h => by rw [hsv] at h; rw [h] at hdone; exact hdone)
    cases hm with
    | receiveEnd =>
      rename_i rd' _ _
      exact key rd' tr rfl
    | receiveEndSelected =>
      rename_i rd' kept _ _ _
      exact key rd' kept rfl
  | discardContent d hr =>
    cases hm with
    | receiveData =>
      rename_i rd' hr' _
      rw [hr] at hr'; cases hr'
    | discard => exact inv_quiet' hinv hsv (.inl hr)


/-! ## A finished message never leaves the engine in a body -/

theorem body_full_contra {server : Bool} {stop : Option Http1Spec.After} {evIns : List Input}
    {k b : Nat} {hd : Input} {pieces0 : List Bytes} {kind : BodyKind} {rest : Bytes}
    (hform : HeadForm server stop evIns) (hnb : NoBlank evIns) (hstop : stop = some (.next rest))
    (hhd : HeadIn server hd kind) (hho : headOnly kind = false)
    (heq : Blanks k ++ hd :: pieces0.map Input.content = Blanks b ++ evIns) : False := by
  have hp : Blanks k ++ hd :: pieces0.map Input.content <+: Blanks b ++ evIns := by
    rw [heq]; exact List.prefix_refl _
  obtain ⟨hkb, _⟩ := prefix_blanks hnb (headIn_ne_blank hhd) hp
  subst hkb
  have he := List.append_cancel_left heq
  rcases hform with rfl | ⟨hd', kind', bodyIns, rfl, hhd', hbs⟩ | ⟨x, m, rfl⟩
  · cases he
  · simp only [List.cons.injEq] at he
    obtain ⟨rfl, hb⟩ := he
    have := headIn_unique hhd hhd'
    subst this
    obtain ⟨pieces, tail, rfl, _, _, _, _, hn⟩ := hbs
    rcases hn rest hstop with h | ⟨t, rfl⟩
    · rw [hho] at h; cases h
    · have hmem : Input.endBody t ∈ pieces0.map Input.content := by rw [hb]; simp
      simp at hmem
  · simp only [List.cons.injEq] at he
    exact headIn_ne_rejectedHead hhd x m he.1

theorem inv_next {dcfg : DecoderConfig} {dec : Decoder} {ε : Type} {enc : Encoder ε}
    {s : State} {w : Wire} {side : Side} {rest : Bytes}
    (hco : CodecObligations dec dcfg s.server enc) (hinv : Inv s w) (hside : w.side = some side)
    (hstop : (dec.read dcfg side w.input w.conn).stop = some (.next rest))
    (hf : CodecFeeds dcfg dec s.server w.side w.input w.conn w.taken) :
    Inv s { w with input := rest, taken := [] } := by
  refine ⟨hinv.stop, fun _ _ => .inl ⟨0, rfl, fun h => absurd h (Nat.lt_irrefl 0)⟩, ?_,
    fun _ _ _ => .inl rfl, fun _ h => absurd rfl h, fun _ _ _ h => absurd rfl h⟩
  intro hl rd hr
  exfalso
  obtain ⟨k, hd, pieces0, hhd, htk, _, hho, _⟩ := hinv.body hl rd hr
  have hne : w.taken ≠ [] := by rw [htk]; simp
  cases hsv : s.server
  · obtain ⟨m, fs, hw⟩ := hinv.sideC hl hsv (.inr ⟨rd, hr⟩) hne
    rw [hw] at hside
    cases hside
    rw [hsv] at hco hf hhd
    rw [hw] at hf
    obtain ⟨b, evIns, eofs, heq, hnb, _, hnext, hform⟩ := client_feeds hco hf
    obtain ⟨he, _⟩ := hnext rest hstop
    rw [he, List.append_nil, htk] at heq
    exact body_full_contra (clientForm hform) (fun x hx => hnb x (by rw [he]; simpa using hx))
      hstop hhd hho heq
  · have hw := hinv.sideS hsv hne
    rw [hw] at hside
    cases hside
    rw [hsv] at hco hf hhd
    rw [hw] at hf
    obtain ⟨b, evIns, eofs, heq, hnb, _, hnext, hform⟩ := server_feeds hco hf
    obtain ⟨he, _⟩ := hnext rest hstop
    rw [he, List.append_nil, htk] at heq
    exact body_full_contra (serverForm hform) (fun x hx => hnb x (by rw [he]; simpa using hx))
      hstop hhd hho heq

/-! ## The invariant along `Fed` -/

theorem codecInput_not_drain {side : Side} {ev : Event} {i : Input} (h : CodecInput side ev i) :
    i ≠ .drainTransport ∧ i ≠ .drainUser := by
  cases h <;> simp

theorem each2_not_drain {side : Side} {evs : List Event} {ins : List Input}
    (h : Http1Spec.Each2 (CodecInput side) evs ins) : ∀ x ∈ ins, x ≠ .drainTransport ∧ x ≠ .drainUser := by
  induction h with
  | nil => intro x hx; cases hx
  | cons hab _ ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact codecInput_not_drain hab
    · exact ih x hx

theorem feeds_not_drain {dcfg : DecoderConfig} {dec : Decoder} {server : Bool}
    {side : Option Side} {input : Bytes} {conn : Http1Spec.ConnEnd} {ins : List Input}
    (hf : CodecFeeds dcfg dec server side input conn ins) :
    ∀ x ∈ ins, x ≠ .drainTransport ∧ x ≠ .drainUser := by
  unfold CodecFeeds at hf
  split at hf
  · obtain ⟨blanks, evs, eof, _, he2, heof, rfl⟩ := hf
    intro x hx
    simp only [List.mem_append, List.mem_replicate] at hx
    rcases hx with (⟨_, rfl⟩ | hx) | hx
    · simp
    · exact each2_not_drain he2 x hx
    · split at heof
      · obtain ⟨i, hi, rfl⟩ := heof
        simp at hx; subst hx
        cases hi <;> simp
      · rw [heof] at hx; cases hx
  · rcases hf with ⟨_, rfl⟩ | ⟨_, _, i, hi, rfl⟩
    · intro x hx; simp at hx; subst hx; simp
    · intro x hx; simp at hx; subst hx; cases hi <;> simp

theorem offered_not_drain {dcfg : DecoderConfig} {dec : Decoder} {s : State} {w : Wire}
    {i : Input} (ho : Offered dcfg dec s w i) : i ≠ .drainTransport ∧ i ≠ .drainUser := by
  unfold Offered at ho
  split at ho
  · obtain ⟨ins, hf, hp⟩ := ho
    exact feeds_not_drain hf i (hp.subset (by simp))
  · obtain ⟨ins, hf, hp⟩ := ho
    exact feeds_not_drain hf i (hp.subset (by simp))
  · rcases ho with ⟨d, _, _, rfl⟩ | ⟨_, l, hi⟩
    · simp
    · obtain ⟨c, rfl⟩ := eofInput_eof hi; simp
  · obtain ⟨_, l, hi⟩ := ho
    obtain ⟨c, rfl⟩ := eofInput_eof hi; simp
  · exact ho.elim

theorem inv_initial (server : Bool) (recovery : Option Recovery) :
    Inv (initial server recovery) ⟨[], .open, none, []⟩ :=
  ⟨fun _ _ _ => rfl, fun _ _ => .inl ⟨0, rfl, fun h => absurd h (Nat.lt_irrefl 0)⟩,
    fun _ _ h => (by cases h), fun _ _ h => (by cases h), fun _ h => absurd rfl h,
    fun _ _ _ h => absurd rfl h⟩

/-- Every state and wire `Fed` reaches satisfy the invariant. -/
theorem fed_inv {cfg : Config} {facts : ApplicationFacts} {dcfg : DecoderConfig} {dec : Decoder}
    {ε : Type} {enc : Encoder ε} {server : Bool} (hco : CodecObligations dec dcfg server enc) :
    ∀ {s : State} {w : Wire}, Fed cfg facts dcfg dec s w → s.server = server → Inv s w := by
  intro s w hfed
  induction hfed with
  | start sv rec => intro _; exact inv_initial sv rec
  | arrive more conn _ _ ih =>
    intro hs
    have h := ih hs
    exact ⟨h.stop, h.head, h.body, h.paused, h.sideS, h.sideC⟩
  | @lower s t w i o _ ho ht ih =>
    intro hs
    have hss : s.server = server := (transition_server ht).symm.trans hs
    have hinv := ih hss
    have hl : s.live = true := by
      cases ht with
      | move _ _ hl _ => exact hl
      | drainTransport => exact absurd rfl (offered_not_drain ho).1
      | drainUser => exact absurd rfl (offered_not_drain ho).2
    have hco' : CodecObligations dec dcfg s.server enc := by rw [hss]; exact hco
    exact inv_lower hinv (next_of_offered hco' hinv hl ho) ht
  | other _ hfb ht ih =>
    intro hs
    exact inv_other (ih ((transition_server ht).symm.trans hs)) hfb ht
  | @next s w side rest _ hside _ hstop hfeeds ih =>
    intro hs
    have hco' : CodecObligations dec dcfg s.server enc := by rw [hs]; exact hco
    exact inv_next hco' (ih hs) hside hstop hfeeds

/-! ## `consumes` -/

/-- The engine takes every input the lower layer offers while the connection is
live (`Obligations.consumes`). -/
theorem satEngine_consumes (cfg : Config) (facts : ApplicationFacts) (sf : SendFacts)
    (dcfg : DecoderConfig) (dec : Decoder) {ε : Type} (enc : Encoder ε) :
    ∀ st w i, CodecObligations dec dcfg ((satEngine cfg facts sf enc).view st).server enc →
      Fed cfg facts dcfg dec ((satEngine cfg facts sf enc).view st) w →
      ((satEngine cfg facts sf enc).view st).live = true →
      Offered dcfg dec ((satEngine cfg facts sf enc).view st) w i →
      ((satEngine cfg facts sf enc).step st i).isSome = true := by
  intro st w i hco hfed hl ho
  have hinv := fed_inv hco hfed rfl
  have hn := next_of_offered hco hinv hl ho
  obtain ⟨o, t, ht, hcw⟩ := next_step (cfg := cfg) (facts := facts) hinv hl hn
  obtain ⟨w', hw⟩ := stepOk_of_closeWrites (sf := sf) (enc := enc) (st := st) ht hcw
  exact satEngine_isSome hw

/-- The satisfying engine meets every field of the engine spec's obligations,
for every configuration, application facts, sender facts, decoder and
encoder. -/
theorem satEngine_obligations (cfg : Config) (facts : ApplicationFacts) (sf : SendFacts)
    (dcfg : DecoderConfig) (dec : Decoder) {ε : Type} (enc : Encoder ε) :
    Obligations cfg facts sf dcfg dec enc (satEngine cfg facts sf enc) :=
  ⟨satEngine_start cfg facts sf enc, satEngine_steps cfg facts sf enc,
    satEngine_writes cfg facts sf enc, satEngine_accepts cfg facts sf enc,
    satEngine_consumes cfg facts sf dcfg dec enc⟩

end HttpSpec.Interface
