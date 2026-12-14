module

public import EntropySatisfiable.Roles

@[expose] public section

namespace EntropySpec.Satisfiable

open Wire EntropySpec

/-! ## Runs: the engine does each thing

Each obligation that asks for a draw is met by a call that returns a value,
not by a call that never returns. The runs open connection 0 on a fresh
engine and make every call. Draws that cannot fail are shown for every
generator, algorithm, token design and seed. Port selection with Algorithm 1
or 2, a query attempt, and a second connection ID on the same connection
depend on the keystream's bytes, so they run on a concrete generator,
`counting`, whose keystream byte `i` is `i mod 256`. -/

section
variable (G : Generator) (alg : PortAlgorithm) (src : ResetTokenSource) (seed : Seed)

/-- Connection 0, just opened. -/
def row0 : Row :=
  ⟨Stream.new (childSeed G ⟨seed, rootStart alg⟩), rootStart alg, none, false, none, [], [], []⟩

/-- A fresh engine with connection 0 opened. -/
def opened : State :=
  { create G alg seed with
    root := ⟨seed, rootStart alg + 32⟩
    rows := Function.update (fun _ => none) 0 (some (row0 G alg seed)) }

theorem opened_row : (opened G alg seed).rows 0 = some (row0 G alg seed) := by simp [opened]

theorem small_pos {n : Nat} (h : n ≤ 2 ^ 32) : n ≤ keystreamLength := by
  unfold keystreamLength; omega

/-- Opening connection 0 on a fresh engine is a transition. -/
theorem run_open (hfit : rootStart alg + 32 ≤ keystreamLength) :
    openRow G (create G alg seed) 0 = some (opened G alg seed) ∧
      (engine G alg src).Reachable seed (opened G alg seed) := by
  have h : openRow G (create G alg seed) 0 = some (opened G alg seed) := by
    unfold openRow create
    dsimp only
    rw [ite_eq_left hfit]
    rfl
  exact ⟨h, .next .create (Next.openRow 0 h)⟩

/-- A live connection closes, leaves no row, and its key can immediately be
opened again with a fresh fork and empty per-connection records. -/
theorem run_close (hfit : rootStart alg + 64 ≤ keystreamLength) :
    ∃ closed reopened,
      (engine G alg src).Reachable seed (opened G alg seed) ∧
      closeRow (opened G alg seed) 0 = some closed ∧ closed.rows 0 = none ∧
      openRow G closed 0 = some reopened ∧
      (engine G alg src).Reachable seed reopened ∧
      ∃ r, reopened.rows 0 = some r ∧ r.issued = [] ∧ r.contexts = [] ∧ r.tokens = [] ∧
        r.window = rootStart alg + 32 := by
  have hr := (run_open G alg src seed (by omega)).2
  let closed := { opened G alg seed with rows := Function.update (opened G alg seed).rows 0 none }
  have hc : closeRow (opened G alg seed) 0 = some closed := by
    simp [closeRow, opened_row, closed]
  have hn : closed.rows 0 = none := by simp [closed]
  have hb : closed.root.pos + 32 ≤ keystreamLength := by
    simpa [closed, opened, Nat.add_assoc] using hfit
  let reopened := { closed with
    root := (fork G closed.root).2
    rows := Function.update closed.rows 0
      (some ⟨(fork G closed.root).1, closed.root.pos, none, false, none, [], [], []⟩) }
  have ho : openRow G closed 0 = some reopened := by
    simp only [openRow, hn, hb, ↓reduceIte]; rfl
  refine ⟨closed, reopened, hr, hc, hn, ho, .next (.next hr (Next.closeRow 0 hc))
    (Next.openRow 0 ho), ?_⟩
  refine ⟨⟨(fork G closed.root).1, closed.root.pos, none, false, none, [], [], []⟩,
    ?_, rfl, rfl, rfl, rfl⟩
  simp [reopened]

theorem rowStep_of_some {c : Call} {e : State} {k : Nat} {r : Row} (hr : e.rows k = some r)
    {a : (Call.spec G alg src c).Out} {s' : Stream}
    (hd : (Call.spec G alg src c).draw e k r.stream = some (a, s')) (hb : s'.pos ≤ keystreamLength) :
    rowStep (Call.spec G alg src c) e k = some (a, afterDraw _ e k r a s') := by
  rw [rowStep_of_draw hr, hd]
  dsimp only
  rw [ite_eq_left hb]

theorem drawFresh_nil (len : Nat) (s : Stream) :
    drawFresh G [] len s = some (G.window s.seed s.pos len, s.skip len) := by
  have hx : ∃ k, G.window s.seed (s.pos + len * k) len ∉ ([] : List Bytes) := ⟨0, List.not_mem_nil⟩
  have h0 : Nat.find hx = 0 := (Nat.find_eq_zero hx).2 List.not_mem_nil
  unfold drawFresh
  rw [dite_eq_left hx, h0]
  simp

theorem within_of_lt (cap : Nat) (avoid : List Bytes) (len : Nat) (s : Stream)
    (h : avoid.length < cap) :
    issueConnectionIdWithin G cap avoid len s = drawFresh G avoid len s := by
  unfold issueConnectionIdWithin
  rw [ite_eq_left h]
  rfl

theorem bind_some {α β : Type} {d : Draw α} {f : α → Draw β} {s : Stream} {a : α} {s' : Stream}
    (h : d s = some (a, s')) : (d >>= f) s = f a s' := by
  simp [Bind.bind, StateT.bind, h]

open Classical in
/-- The rejection loop accepts its first word when that word is at least the
threshold. -/
theorem randomBelow_first (s : Stream) (bound : Nat) (h0 : bound ≠ 0)
    (h : threshold bound ≤ wordAt G s 0) :
    randomBelow G s bound = some (wordAt G s 0 % bound, s.skip 8) := by
  have hx : ∃ k, Accepts G s bound k := ⟨0, h⟩
  have hf : Nat.find hx = 0 := (Nat.find_eq_zero hx).2 h
  unfold randomBelow
  rw [ite_eq_right h0, dite_eq_left hx, hf]

/-- Every call on connection 0 that cannot fail returns its value: the
values of RFC 5452 9.2, RFC 9000 5.1, 7.2, 8.1.4, 8.2.1, 10.3, 10.3.2 and
17.4, and RFC 8446 4.1.2, 4.1.3, 4.3.2 and 4.6.1. -/
theorem run_draws :
    let e := opened G alg seed
    let s := (row0 G alg seed).stream
    (∃ e', (resolver G alg src).queryId e 0 = some (leNat (fill G s 2).1, e')) ∧
      (∃ e', (quic G alg src).issueConnectionId e 0 = some (G.window s.seed 0 cidLength, e')) ∧
      (∃ e', (quic G alg src).pathChallengeData e 0 = some ((fill G s 8).1, e')) ∧
      (∃ e', (quic G alg src).resetFiller e 0 16 = some ((fill G s 16).1, e')) ∧
      (∃ e', (quic G alg src).spinDisabled e 0 = some (decide (wordAt G s 0 % 16 = 0), e')) ∧
      (∃ e', (quic G alg src).spinValue e 0 =
        some (decide (((fill G s 1).1.headD (byte 0)).val % 2 = 1), e')) ∧
      (∀ cid, ∃ t e', (quic G alg src).resetToken e 0 cid = some (t, e') ∧ t.length = 16) ∧
      (∃ e', (quicClient G alg src).initialDcid e 0 = some ((fill G s 8).1, e')) ∧
      (∃ e', (quicServer G alg src).tokenNonce e 0 = some ((fill G s 16).1, e')) ∧
      (∃ e', (tlsClient G alg src).clientRandom e 0 = some ((fill G s 32).1, e')) ∧
      (∃ e', (tlsClient G alg src).legacySessionId e 0 = some ((fill G s 32).1, e')) ∧
      (∃ e', (tlsServer G alg src).serverRandom e 0 none = some ((fill G s 32).1, e')) ∧
      (∃ e', (tlsServer G alg src).ticketAgeAdd e 0 = some (leNat (fill G s 4).1, e')) ∧
      (∃ e', (tlsServer G alg src).certificateRequestContext e 0 =
        some (G.window s.seed 0 contextLength, e')) := by
  intro e s
  have hr := opened_row G alg seed
  have bytes : ∀ (c : Call) (n : Nat) {a : (Call.spec G alg src c).Out},
      (Call.spec G alg src c).draw e 0 s = some (a, s.skip n) → n ≤ 2 ^ 32 →
      ∃ e', rowStep (Call.spec G alg src c) e 0 = some (a, e') := by
    intro c n a hd hn
    exact ⟨_, rowStep_of_some G alg src hr hd (small_pos (by simp [s, row0, Stream.skip, Stream.new]; exact hn))⟩
  have havoid : avoid src e 0 = [] := by cases src <;> simp [avoid, e, opened, row0, create]
  refine ⟨bytes .queryId 2 rfl (by norm_num), bytes .issueConnectionId cidLength ?_ (by decide),
    bytes .pathChallengeData 8 rfl (by norm_num), bytes (.resetFiller 16) 16 rfl (by norm_num),
    bytes .spinDisabled 8 ?_ (by norm_num), bytes .spinValue 1 rfl (by norm_num), fun cid => ?_,
    bytes .initialDcid 8 rfl (by norm_num), bytes .tokenNonce 16 rfl (by norm_num),
    bytes .clientRandom 32 rfl (by norm_num), bytes .legacySessionId 32 rfl (by norm_num),
    bytes (.serverRandom none) 32 rfl (by norm_num), bytes .ticketAgeAdd 4 rfl (by norm_num),
    bytes .certificateRequestContext contextLength ?_ (by decide)⟩
  · show issueConnectionIdWithin G cidCapacity (avoid src e 0) cidLength s = _
    rw [havoid, within_of_lt G _ _ _ _ (by unfold cidCapacity; norm_num), drawFresh_nil]
    rfl
  · show (drawBelow G 16 >>= fun v => pure (decide (v = 0))) s = _
    have h16 : drawBelow G 16 s = some (wordAt G s 0 % 16, s.skip 8) :=
      randomBelow_first G s 16 (by decide) (by simp [threshold])
    rw [bind_some h16]
    rfl
  · cases src with
    | random =>
      obtain ⟨e', h⟩ := bytes (.resetToken cid) 16 rfl (by norm_num)
      exact ⟨_, e', h, by simp⟩
    | keyed =>
      obtain ⟨e', h⟩ := bytes (.resetToken cid) 0 rfl (by norm_num)
      exact ⟨_, e', h, by simp [(prf G _ cid).length_eq]⟩
  · show drawFresh G (usedContexts e 0) contextLength s = _
    have : usedContexts e 0 = [] := by simp [usedContexts, e, opened, row0]
    rw [this, drawFresh_nil]
    rfl

/-- RFC 9000 10.3 and 10.3.2: with a static key, a stateless reset is sent
with the keyed token and the connection ID is recorded as revealed. -/
theorem run_statelessReset (cid : Bytes) (hlen : cid.length = cidLength) :
    statelessReset G alg .keyed (opened G alg seed) cid =
      some ((prf G (keyAt G seed (resetPos alg)) cid).bytes.take 16,
        { opened G alg seed with revealed := [cid] }) := by
  unfold statelessReset
  rw [ite_eq_left (by simp [opened, create, cidCapacity, hlen])]
  rfl

/-- RFC 9000 10.3 and 10.3.2 with random tokens: connection 0 draws the token
for `cid` (16 bytes of its stream); a stateless reset for `cid` then carries
that token, and `cid` is recorded as revealed. -/
theorem run_statelessReset_random (cid : Bytes) (hlen : cid.length = cidLength) :
    let s := (row0 G alg seed).stream
    ∃ e1 e2, (quic G alg .random).resetToken (opened G alg seed) 0 cid = some ((fill G s 16).1, e1) ∧
      (quic G alg .random).statelessReset e1 cid = some ((fill G s 16).1, e2) ∧
      cid ∈ (quic G alg .random).revealed e2 := by
  intro s
  have hr := opened_row G alg seed
  have h1 := rowStep_of_some G alg .random (c := .resetToken cid) hr (a := (fill G s 16).1)
    (s' := s.skip 16) rfl (small_pos (by simp [s, row0, Stream.new, Stream.skip]))
  let e1 := afterDraw (Call.spec G alg .random (.resetToken cid)) (opened G alg seed) 0 (row0 G alg seed)
    (fill G s 16).1 (s.skip 16)
  have hrows : ∀ k r, e1.rows k = some r → r.tokens = [(cid, (fill G s 16).1)] := by
    intro k r hk
    simp only [e1, afterDraw, Function.update_apply] at hk
    split_ifs at hk with h0
    · cases hk; simp [Call.spec, hlen, row0]
    · simp [opened, h0] at hk
  have hex : ∃ t k r, e1.rows k = some r ∧ (cid, t) ∈ r.tokens :=
    ⟨(fill G s 16).1, 0,
      (Call.spec G alg .random (.resetToken cid)).upd (fill G s 16).1 { row0 G alg seed with stream := s.skip 16 },
      by simp [e1, afterDraw],
      by simp [Call.spec, hlen, row0]⟩
  have hchoose : Classical.choose hex = (fill G s 16).1 := by
    obtain ⟨k, r, hk, hm⟩ := Classical.choose_spec hex
    rw [hrows k r hk] at hm
    simpa using hm
  have hroom : (e1.history ++ e1.revealed).length < cidCapacity := by
    simp [e1, afterDraw, Call.spec, opened, create, cidCapacity]
  refine ⟨e1, { e1 with revealed := e1.revealed ++ [cid] }, h1, ?_, by simp [quic]⟩
  show statelessReset G alg .random e1 cid = _
  unfold statelessReset
  rw [ite_eq_left ⟨hroom, hlen⟩]
  dsimp only
  rw [dite_eq_left hex, hchoose]

theorem alg2_first (r : PortRange) (suitable : Nat → Bool) (c : Nat) (s : Stream) (i : Nat) (s' : Stream)
    (h : drawBelow G r.count s = some (i, s')) (hs : suitable (r.low + i) = true) :
    alg2 G r suitable (c + 1) s = some (some (r.low + i), s') := by
  simp [alg2, Bind.bind, StateT.bind, h, hs, Pure.pure, StateT.pure]

open Classical in
theorem suitable_opened (d : Option Destination) : suitable (opened G alg seed) 0 d = fun _ => true := by
  funext p
  unfold suitable
  rw [decide_eq_true_iff]
  intro k' hk' r hr
  simp [opened, hk'] at hr

/-- RFC 6056 3.3: a selection on connection 0 returns the port the
algorithm gives when every port is suitable. -/
theorem run_select {d : Option Destination} {p : Nat} {st : PortState} {s' : Stream}
    (hd : selectPort G alg portRange (fun _ => true) d (opened G alg seed).ports (row0 G alg seed).stream =
      some ((some p, st), s'))
    (hb : s'.pos ≤ keystreamLength) :
    ∃ e', (ports G alg src).select (opened G alg seed) 0 d = some (some p, e') ∧
      (ports G alg src).sourcePort e' 0 = some p ∧ (ports G alg src).destination e' 0 = d ∧
      ∃ r, e'.rows 0 = some r ∧ r.stream = s' := by
  have hd' : (Call.spec G alg src (.select d)).draw (opened G alg seed) 0 (row0 G alg seed).stream =
      some ((some p, st), s') := by
    show selectPort G alg portRange (suitable (opened G alg seed) 0 d) d _ _ = _
    rw [suitable_opened]
    exact hd
  have h := rowStep_of_some G alg src (opened_row G alg seed) hd' hb
  refine ⟨_, by show (rowStep _ _ 0).map _ = _; rw [h]; rfl, ?_, ?_, ?_⟩
  · simp [ports, afterDraw, Call.spec]
  · simp [ports, afterDraw, Call.spec]
  · exact ⟨(Call.spec G alg src (.select d)).upd (some p, st) { row0 G alg seed with stream := s' },
      by simp [afterDraw], (upd_stream G alg src (.select d) _ _).1⟩

/-- RFC 6056 3.3.3 and 3.3.4: Algorithms 3 and 4 select a port for
connection 0 toward a destination, for every generator. -/
theorem run_select_hashed (dst : Destination) :
    (∃ p e', (ports G .hashed src).select (opened G .hashed seed) 0 (some dst) = some (some p, e')) ∧
      ∃ p e', (ports G (.doubleHashed 8) src).select (opened G (.doubleHashed 8) seed) 0 (some dst) =
        some (some p, e') := by
  constructor
  · obtain ⟨e', h, -⟩ := run_select G .hashed src seed (d := some dst) rfl
      (small_pos (by simp [row0, Stream.new]))
    exact ⟨_, e', h⟩
  · obtain ⟨e', h, -⟩ := run_select G (.doubleHashed 8) src seed (d := some dst) rfl
      (small_pos (by simp [row0, Stream.new]))
    exact ⟨_, e', h⟩

theorem alg5_first (r : PortRange) (N c next : Nat) (s : Stream) (i : Nat) (s' : Stream)
    (h : drawBelow G N s = some (i, s')) :
    alg5 G r (fun _ => true) N (c + 1) next s =
      some ((some (r.low + (next + i + 1) % 2 ^ 32 % r.count), (next + i + 1) % 2 ^ 32), s') := by
  simp [alg5, Bind.bind, StateT.bind, h, Pure.pure, StateT.pure]

/-- RFC 6056 3.3.5: Algorithm 5 with N = 1 selects a port for connection 0,
for every generator. -/
theorem run_select_randomIncrements (dst : Option Destination) :
    ∃ p e', (ports G (.randomIncrements 1) src).select (opened G (.randomIncrements 1) seed) 0 dst =
      some (some p, e') := by
  have h1 : drawBelow G 1 (row0 G (.randomIncrements 1) seed).stream =
      some (wordAt G (row0 G _ seed).stream 0 % 1, (row0 G _ seed).stream.skip 8) :=
    randomBelow_first G _ 1 (by decide) (by simp [threshold])
  obtain ⟨e', h, -⟩ := run_select G (.randomIncrements 1) src seed (d := dst)
    (s' := (row0 G _ seed).stream.skip 8)
    (by
      simp only [selectPort]
      rw [show portRange.count = 64511 + 1 from rfl, bind_some (alg5_first G portRange 1 64511 _ _ _ _ h1)]
      rfl)
    (small_pos (by simp [row0, Stream.new, Stream.skip]))
  exact ⟨_, e', h⟩

end

/-- A concrete generator for the runs that depend on the keystream's bytes:
keystream byte `i` is `i mod 256` for every seed. It is a generator in the
spec's sense (64-byte blocks), not a secure one. -/
def counting : Generator where
  block _ c := (List.range 64).map fun i => byte (c * 64 + i)
  length_block _ _ := by simp

theorem counting_window (seed : Seed) (i n : Nat) :
    counting.window seed i n = (List.range n).map fun k => byte (i + k) := by
  unfold Generator.window
  congr 1
  funext k
  simp only [Generator.byteAt, counting]
  rw [List.getD_eq_getElem _ _ (by simp; exact Nat.mod_lt _ (by norm_num))]
  simp only [List.getElem_map, List.getElem_range]
  rw [Nat.mul_comm, Nat.div_add_mod]

theorem counting_word (seed : Seed) : wordAt counting ⟨seed, 0⟩ 0 = 0x0706050403020100 := by
  simp only [wordAt, counting_window]
  rfl

section
variable (src : ResetTokenSource)

/-- The first draw below the range's size on connection 0 with the counting
generator: its first word is 0x0706050403020100. -/
theorem counting_below (alg : PortAlgorithm) :
    drawBelow counting portRange.count (row0 counting alg Examples.zeroSeed).stream =
      some (0x0706050403020100 % 64512, (row0 counting alg Examples.zeroSeed).stream.skip 8) := by
  have hw : wordAt counting (row0 counting alg Examples.zeroSeed).stream 0 = 0x0706050403020100 :=
    counting_word _
  have := randomBelow_first counting (row0 counting alg Examples.zeroSeed).stream 64512 (by decide)
    (by rw [hw]; decide)
  rw [hw] at this
  exact this

/-- RFC 6056 3.3 and RFC 5452 9.2: when the algorithm gives connection 0
port 1024 + 0x0706050403020100 mod 64512 with the counting generator, a
selection returns that port, and a query attempt on the connection selects
it and draws its ID. -/
theorem run_resolver_of (alg : PortAlgorithm) (dst : Destination)
    (hsel : selectPort counting alg portRange (fun _ => true) (some dst)
      (opened counting alg Examples.zeroSeed).ports (row0 counting alg Examples.zeroSeed).stream =
      some ((some (1024 + 0x0706050403020100 % 64512), (opened counting alg Examples.zeroSeed).ports),
        (row0 counting alg Examples.zeroSeed).stream.skip 8)) :
    (∃ e', (ports counting alg src).select (opened counting alg Examples.zeroSeed) 0 (some dst) =
      some (some (1024 + 0x0706050403020100 % 64512), e')) ∧
    ∃ id e', (resolver counting alg src).querySent (opened counting alg Examples.zeroSeed) 0 (some dst) id
      (1024 + 0x0706050403020100 % 64512) e' := by
  let s := (row0 counting alg Examples.zeroSeed).stream
  obtain ⟨e', h, -, -, r, hr, hrs⟩ := run_select counting alg src Examples.zeroSeed (d := some dst)
    hsel (small_pos (by simp [row0, Stream.new, Stream.skip]))
  refine ⟨⟨e', h⟩, ?_⟩
  have hq := rowStep_of_some counting alg src (c := .queryId) hr rfl
    (small_pos (by simp [hrs, row0, Stream.new, Stream.skip]))
  have hsend : sendQuery counting alg src (opened counting alg Examples.zeroSeed) 0 (some dst) =
      some ((leNat (counting.window r.stream.seed r.stream.pos 2), 1024 + 0x0706050403020100 % 64512),
        afterDraw (Call.spec counting alg src .queryId) e' 0 r
          (leNat (counting.window r.stream.seed r.stream.pos 2)) (r.stream.skip 2)) := by
    unfold sendQuery
    rw [show select counting alg src (opened counting alg Examples.zeroSeed) 0 (some dst) = _ from h]
    dsimp only
    rw [hq]
    rfl
  exact ⟨_, _, hsend⟩

/-- RFC 6056 3.3.2 and RFC 5452 9.2: with Algorithm 2 and the counting
generator, connection 0 is given port 1024 + 0x0706050403020100 mod 64512,
and a query attempt on it selects that port and draws its ID. -/
theorem run_resolver (dst : Destination) :
    (∃ e', (ports counting .redraw src).select (opened counting .redraw Examples.zeroSeed) 0 (some dst) =
      some (some (1024 + 0x0706050403020100 % 64512), e')) ∧
    ∃ id e', (resolver counting .redraw src).querySent (opened counting .redraw Examples.zeroSeed) 0 (some dst) id
      (1024 + 0x0706050403020100 % 64512) e' :=
  run_resolver_of src .redraw dst (by
    show (alg2 counting portRange (fun _ => true) portRange.count >>= fun p => pure (p, _)) _ = _
    rw [show portRange.count = 64511 + 1 from rfl,
      bind_some (alg2_first counting portRange (fun _ => true) 64511 _ _ _ (counting_below .redraw) rfl)]
    rfl)

/-- RFC 6056 3.3.1 and RFC 5452 9.2: with Algorithm 1 and the counting
generator, connection 0 is given port 1024 + 0x0706050403020100 mod 64512
(the drawn port is suitable, so the upward scan stops at once), and a query
attempt on it selects that port and draws its ID. -/
theorem run_resolver_simple (dst : Destination) :
    (∃ e', (ports counting .simple src).select (opened counting .simple Examples.zeroSeed) 0 (some dst) =
      some (some (1024 + 0x0706050403020100 % 64512), e')) ∧
    ∃ id e', (resolver counting .simple src).querySent (opened counting .simple Examples.zeroSeed) 0 (some dst) id
      (1024 + 0x0706050403020100 % 64512) e' :=
  run_resolver_of src .simple dst (by
    show (alg1 counting portRange (fun _ => true) >>= fun p => pure (p, _)) _ = _
    have h1 : alg1 counting portRange (fun _ => true) (row0 counting .simple Examples.zeroSeed).stream =
        some (scanUp portRange (fun _ => true) portRange.count (portRange.low + 0x0706050403020100 % 64512),
          (row0 counting .simple Examples.zeroSeed).stream.skip 8) := by
      unfold alg1
      rw [bind_some (counting_below .simple)]
      rfl
    rw [bind_some h1, show portRange.count = 64511 + 1 from rfl]
    rfl)

/-- RFC 9000 5.1: two connection IDs issued on connection 0 with the
counting generator are its keystream bytes 0-7 and 8-15, and differ. With a
static key the first is then in `avoid` for every live connection. -/
theorem run_two_cids :
    let e := opened counting .redraw Examples.zeroSeed
    let s := (row0 counting .redraw Examples.zeroSeed).stream
    ∃ e1 e2, (quic counting .redraw src).issueConnectionId e 0 = some (counting.window s.seed 0 8, e1) ∧
      (quic counting .redraw src).issueConnectionId e1 0 = some (counting.window s.seed 8 8, e2) ∧
      counting.window s.seed 0 8 ≠ counting.window s.seed 8 8 := by
  intro e s
  have hr := opened_row counting .redraw Examples.zeroSeed
  have hne : counting.window s.seed 0 8 ≠ counting.window s.seed 8 8 := by
    rw [counting_window, counting_window]; decide
  have h1 := rowStep_of_some counting .redraw src (c := .issueConnectionId) hr
    (a := counting.window s.seed 0 8) (s' := s.skip 8)
    (by
      show issueConnectionIdWithin counting cidCapacity (avoid src e 0) 8 s = _
      have : avoid src e 0 = [] := by cases src <;> simp [avoid, e, opened, row0, create]
      rw [this, within_of_lt counting _ _ _ _ (by unfold cidCapacity; norm_num), drawFresh_nil]
      rfl)
    (small_pos (by simp [s, row0, Stream.new, Stream.skip]))
  let e1 := afterDraw (Call.spec counting .redraw src .issueConnectionId) e 0 (row0 counting .redraw Examples.zeroSeed)
    (counting.window s.seed 0 8) (s.skip 8)
  have hr1 : e1.rows 0 = some { row0 counting .redraw Examples.zeroSeed with
      stream := s.skip 8, issued := [counting.window s.seed 0 8] } := by
    simp [e1, afterDraw, Call.spec, row0]
  have havoid : avoid src e1 0 ⊆ [counting.window s.seed 0 8] := by
    cases src
    · simp [avoid, hr1, row0]
    · simp [avoid, e1, afterDraw, Call.spec, e, opened, create]
  have hfresh : ∀ (used : List Bytes), used ⊆ [counting.window s.seed 0 8] →
      drawFresh counting used 8 (s.skip 8) = some (counting.window s.seed 8 8, (s.skip 8).skip 8) := by
    intro used hu
    have hnot : counting.window s.seed 8 8 ∉ used := fun hm => hne (List.mem_singleton.1 (hu hm)).symm
    have hx : ∃ k, counting.window (s.skip 8).seed ((s.skip 8).pos + 8 * k) 8 ∉ used :=
      ⟨0, by simpa [s, row0, Stream.new, Stream.skip] using hnot⟩
    have h0 : Nat.find hx = 0 :=
      (Nat.find_eq_zero hx).2 (by simpa [s, row0, Stream.new, Stream.skip] using hnot)
    unfold drawFresh
    rw [dite_eq_left hx, h0]
    simp [s, row0, Stream.new, Stream.skip]
  have hlen : (avoid src e1 0).length < cidCapacity := by
    cases src
    · simp [avoid, hr1, row0, cidCapacity]
    · simp [avoid, e1, afterDraw, Call.spec, e, opened, create, cidCapacity]
  have h2 := rowStep_of_some counting .redraw src (c := .issueConnectionId) hr1
    (by
      show issueConnectionIdWithin counting cidCapacity (avoid src e1 0) 8 (s.skip 8) = _
      rw [within_of_lt counting _ _ _ _ hlen]
      exact hfresh _ havoid)
    (small_pos (by simp [s, row0, Stream.new, Stream.skip]))
  exact ⟨_, _, h1, h2, hne⟩

end

/-- Core's stream returns its draws: 16 bytes, a fork, and a uniform value
below 16 (every word is accepted for a power of two), for every generator
and seed. -/
theorem run_stream (G : Generator) (seed : Seed) :
    (streamModel G).fill (Stream.new seed) 16 = some (fill G (Stream.new seed) 16) ∧
      (streamModel G).fork (Stream.new seed) = some (fork G (Stream.new seed)) ∧
      (streamModel G).randomBelow (Stream.new seed) 16 =
        some (wordAt G (Stream.new seed) 0 % 16, (Stream.new seed).skip 8) := by
  refine ⟨?_, ?_, ?_⟩
  · show (if (Stream.new seed).pos + 16 ≤ keystreamLength then some (fill G (Stream.new seed) 16)
      else none) = _
    exact ite_eq_left (small_pos (by simp [Stream.new]))
  · show (if (Stream.new seed).pos + 32 ≤ keystreamLength then some (fork G (Stream.new seed))
      else none) = _
    exact ite_eq_left (small_pos (by simp [Stream.new]))
  change (FiniteSampler.draw G (Stream.new seed) 16).1 = _
  rw [FiniteSampler.draw_eq]
  rw [randomBelow_first G _ 16 (by decide) (by simp [threshold])]
  exact ite_eq_left (small_pos (by simp [Stream.new, Stream.skip]))

/-- RFC 9293 3.4.1: on a microsecond world clock the engine's ISN at time
1000 is 250 counts past F() of the pair, for every generator. -/
theorem run_iss (G : Generator) (e : State) (p : SocketPair) :
    iss G 1000000 e 1000 p = (250 + isnHash G (keyAt G e.root.seed 0) p) % 2 ^ 32 := by
  simp [iss, isn, isnClock, isnRate]

/-! ## The conflict the RFC 9000 5.1.1 limit removes

Before the limit, `QuicEndpointObligations.issueConnectionId` was
`RealizesRow E i.issueConnectionId (fun _ e k => issueConnectionId G (i.avoid e k) i.cidLength)`:
an engine had to issue an ID whenever the draw gave one. With `avoid_own`
and `issued_grows`, unchanged, every issue adds an ID to `avoid` that was
not in it, so a peer that keeps retiring IDs on one live connection makes
`avoid` grow past any bound the engine sets. With a static key the IDs of
closed connections stay in `avoid` too (`avoid_others`, RFC 9000 10.3.2).
That is against the capacity rule: what an untrusted source can grow must
be bounded at a refusal the protocol has. RFC 9000 5.1.1 has that refusal
("An endpoint MAY limit the total number of connection IDs issued for each
connection"), and the fixed spec takes it (`issueConnectionIdWithin`,
`QuicEndpointObligations.avoid_bounded`). -/

/-- The old obligations admit no bound on `avoid`: for every engine, the old
`issueConnectionId` rule, `avoid_own`, `issued_grows` and a bound `C` on
`avoid` cannot all hold once a live row has room for `C + 1` issues and the
generator gives a new value within `B` bytes while `avoid` holds at most `C`
IDs. -/
theorem unbounded_before {G : Generator} {E : Engine}
    (avoid issued : E.State → E.Key → List Bytes) (f : E.State → E.Key → Option (Bytes × E.State))
    (len C B : Nat)
    (hissue : RealizesRow E f (fun _ e k => EntropySpec.issueConnectionId G (avoid e k) len))
    (hown : ∀ seed e k, E.Reachable seed e → (E.row e k).isSome → issued e k ⊆ avoid e k)
    (hgrows : Grows E issued f)
    (hbound : ∀ seed e k, E.Reachable seed e → (E.row e k).isSome → (avoid e k).length ≤ C)
    {seed : Seed} {e : E.State} {k : E.Key} {s : Stream}
    (hr : E.Reachable seed e) (hs : E.row e k = some s)
    (hspace : ∀ (used : List Bytes) (t : Stream), t.seed = s.seed → t.pos ≤ s.pos + C * B →
      used.length ≤ C → ∃ v t', drawFresh G used len t = some (v, t') ∧ t'.pos ≤ t.pos + B)
    (hroom : s.pos + (C + 1) * B ≤ keystreamLength) : False := by
  have step : ∀ n, n ≤ C + 1 → ∃ (e' : E.State) (t : Stream) (L : List Bytes), E.Reachable seed e' ∧
      E.row e' k = some t ∧ t.seed = s.seed ∧ t.pos ≤ s.pos + n * B ∧ L.length = n ∧ L.Nodup ∧
      L ⊆ issued e' k := by
    intro n
    induction n with
    | zero =>
      intro _
      exact ⟨e, s, [], hr, hs, rfl, by simp, rfl, List.nodup_nil, List.nil_subset _⟩
    | succ n ih =>
      intro hn
      obtain ⟨e1, t, L, hr1, ht, hseed, hpos, hlen, hnd, hsub⟩ := ih (by omega)
      have hlive : (E.row e1 k).isSome := by rw [ht]; rfl
      have hnB := Nat.mul_le_mul_right B (show n ≤ C by omega)
      have hsucc := Nat.mul_le_mul_right B (show n + 1 ≤ C + 1 by omega)
      have hmul : (n + 1) * B = n * B + B := Nat.succ_mul n B
      obtain ⟨v, t', hd, ht'⟩ := hspace (avoid e1 k) t hseed (by omega) (hbound seed e1 k hr1 hlive)
      have hb : t'.pos ≤ keystreamLength := by omega
      have hd' : EntropySpec.issueConnectionId G (avoid e1 k) len t = some (v, t') := hd
      have h0 := hissue seed e1 k t hr1 ht
      dsimp only at h0
      rw [hd'] at h0
      dsimp only at h0
      rw [ite_eq_left hb] at h0
      obtain ⟨e2, hf, hn2, ht2, hw, -⟩ := h0
      have hiss := (hgrows seed e1 e2 k hr1 hn2 hlive hw).1 v hf
      have hfresh := (drawFresh_fresh G _ _ _ _ _ hd).1
      have hvL : v ∉ L := fun hm => hfresh (hown seed e1 k hr1 hlive (hsub hm))
      have hfw := Forward.drawFresh G _ _ t v t' hd
      refine ⟨e2, t', L ++ [v], .next hr1 hn2, ht2, hfw.1.trans hseed, by omega, by simp [hlen], ?_, ?_⟩
      · rw [← List.concat_eq_append]
        exact List.Nodup.concat hvL hnd
      · intro x hx
        rw [hiss]
        rcases List.mem_append.1 hx with h1 | h1
        · exact List.mem_append_left _ (hsub h1)
        · exact List.mem_append_right _ h1
  obtain ⟨e', t, L, hr', ht, -, -, hlen, hnd, hsub⟩ := step (C + 1) le_rfl
  have hlive : (E.row e' k).isSome := by rw [ht]; rfl
  have h1 := hbound seed e' k hr' hlive
  have h2 := (hnd.subperm (List.Subset.trans hsub (hown seed e' k hr' hlive))).length_le
  omega

/-- The counting generator with one-byte connection IDs meets the premise of
`unbounded_before` for every `C` below 256: the next 256 keystream bytes take
every byte value, so one of them is not among `C` IDs. -/
theorem counting_space (C : Nat) (hC : C < 256) (s : Stream) :
    ∀ (used : List Bytes) (t : Stream), t.seed = s.seed → t.pos ≤ s.pos + C * 256 →
      used.length ≤ C → ∃ v t', drawFresh counting used 1 t = some (v, t') ∧ t'.pos ≤ t.pos + 256 := by
  intro used t _ _ hu
  have hwin : ∀ j, counting.window t.seed (t.pos + 1 * j) 1 = [byte (t.pos + j)] := by
    intro j
    rw [counting_window]
    simp
  have hex : ∃ j, j < 256 ∧ counting.window t.seed (t.pos + 1 * j) 1 ∉ used := by
    refine Classical.byContradiction fun hno => ?_
    have hall : ∀ j, j < 256 → counting.window t.seed (t.pos + 1 * j) 1 ∈ used := by
      intro j hj
      exact Classical.byContradiction fun hm => hno ⟨j, hj, hm⟩
    let L := (List.range 256).map fun j => counting.window t.seed (t.pos + 1 * j) 1
    have hnd : L.Nodup := by
      refine List.Nodup.map_on ?_ List.nodup_range
      intro x hx y hy hxy
      rw [hwin, hwin] at hxy
      have hv := congrArg (fun b : Bytes => (b.headD (byte 0)).val) hxy
      simp only [List.headD_cons, byte_val] at hv
      have := List.mem_range.1 hx
      have := List.mem_range.1 hy
      omega
    have hsub : L ⊆ used := by
      intro x hx
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hx
      exact hall j (List.mem_range.1 hj)
    have := (hnd.subperm hsub).length_le
    simp only [L, List.length_map, List.length_range] at this
    omega
  obtain ⟨j, hj, hnot⟩ := hex
  have hx : ∃ q, counting.window t.seed (t.pos + 1 * q) 1 ∉ used := ⟨j, hnot⟩
  have hmin : Nat.find hx ≤ j := Nat.find_min' hx hnot
  refine ⟨counting.window t.seed (t.pos + 1 * Nat.find hx) 1, t.skip (1 * (Nat.find hx + 1)), ?_, ?_⟩
  · unfold drawFresh
    rw [dite_eq_left hx]
  · simp only [Stream.skip]
    omega

/-- `unbounded_before` with the counting generator and one-byte IDs: under
the old rule no engine with a live row bounds `avoid` below 256. -/
theorem unbounded_before_counting {E : Engine}
    (avoid issued : E.State → E.Key → List Bytes) (f : E.State → E.Key → Option (Bytes × E.State))
    (C : Nat) (hC : C < 256)
    (hissue : RealizesRow E f (fun _ e k => EntropySpec.issueConnectionId counting (avoid e k) 1))
    (hown : ∀ seed e k, E.Reachable seed e → (E.row e k).isSome → issued e k ⊆ avoid e k)
    (hgrows : Grows E issued f)
    (hbound : ∀ seed e k, E.Reachable seed e → (E.row e k).isSome → (avoid e k).length ≤ C)
    {seed : Seed} {e : E.State} {k : E.Key} {s : Stream}
    (hr : E.Reachable seed e) (hs : E.row e k = some s)
    (hroom : s.pos + (C + 1) * 256 ≤ keystreamLength) : False :=
  unbounded_before avoid issued f 1 C 256 hissue hown hgrows hbound hr hs (counting_space C hC s) hroom

/-- The fixed spec refuses the run `unbounded_before` builds: once `avoid` is
at the engine's limit, no connection ID is issued. -/
theorem refused_at_capacity {G : Generator} {E : Engine} {i : QuicEndpointImplementation E}
    (h : QuicEndpointObligations G E i) {seed : Seed} {e : E.State} {k : E.Key} {s : Stream}
    (hr : E.Reachable seed e) (hs : E.row e k = some s)
    (hfull : i.cidCapacity ≤ (i.avoid e k).length) : i.issueConnectionId e k = none := by
  have h0 := h.issueConnectionId seed e k s hr hs
  have hnone : issueConnectionIdWithin G i.cidCapacity (i.avoid e k) i.cidLength s = none := by
    unfold issueConnectionIdWithin
    rw [ite_eq_right (by omega)]
  dsimp only at h0
  rw [hnone] at h0
  exact h0

/-- Both token designs deliver a reset on a reachable run, for a concrete
eight-byte ID. The random design first draws and records the token. -/
theorem run_reset_delivery (src : ResetTokenSource) :
    ∃ before after cid t,
      (engine counting .simple src).Reachable Examples.zeroSeed before ∧
      (quic counting .simple src).statelessReset before cid = some (t, after) ∧
      (engine counting .simple src).Reachable Examples.zeroSeed after ∧
      cid.length = 8 ∧ cid ∈ (quic counting .simple src).revealed after := by
  let cid := counting.window Examples.zeroSeed 0 cidLength
  have hlen : cid.length = cidLength := Generator.length_window _ _ _ _
  have hr := (run_open counting .simple src Examples.zeroSeed (by decide)).2
  cases src with
  | keyed =>
    have hs := run_statelessReset counting .simple Examples.zeroSeed cid hlen
    refine ⟨_, _, cid, _, hr, hs, .next hr (Next.statelessReset cid _ hs), hlen, ?_⟩
    simp [quic]
  | random =>
    obtain ⟨before, after, hd, hs, hm⟩ :=
      run_statelessReset_random counting .simple Examples.zeroSeed cid hlen
    have hb : (engine counting .simple .random).Reachable Examples.zeroSeed before :=
      .next hr (Next.draw (.resetToken cid) 0 _ hd)
    exact ⟨before, after, cid, _, hb, hs, .next hb (Next.statelessReset cid _ hs), hlen, hm⟩

/-- Replace only the sent bytes, preserving the successful operation's
successor state. This is the old contract's output-substitution hole. -/
noncomputable def replaceResetOutput {E : Engine} (i : QuicEndpointImplementation E)
    (bad : Bytes) : QuicEndpointImplementation E :=
  { i with statelessReset := fun e cid => (i.statelessReset e cid).map fun p => (bad, p.2) }

/-- The former field, retained verbatim to exhibit its counterexample. -/
def OldResetObligation (G : Generator) (E : Engine) (i : QuicEndpointImplementation E) : Prop :=
  ∀ seed e cid t e', E.Reachable seed e → i.statelessReset e cid = some (t, e') →
    E.Next e e' ∧ cid ∈ i.revealed e' ∧
      (i.resetTokens = .keyed → ∃ q, E.window e (.secret .resetKey) = some q ∧
        t = (prf G (keyAt G seed q) cid).bytes.take 16)

/-- Every replacement, including empty or wrong sixteen-byte output,
satisfies the former random-mode reset field on all reachable inputs. -/
theorem old_random_reset_accepts_any_output (bad : Bytes) :
    OldResetObligation counting (engine counting .simple .random)
      (replaceResetOutput (quic counting .simple .random) bad) := by
  intro seed e cid t e' hr hs
  obtain ⟨⟨original, after⟩, hd, heq⟩ := Option.map_eq_some_iff.1 hs
  cases heq
  have h := (quic_obligations counting .simple .random (by decide)).statelessReset_spec
    seed e cid original after hr hd
  exact ⟨h.1, h.2.1, fun hkey => by cases hkey⟩

/-- On the concrete random-token run, replacing the sent token by any
different bytes fails the fixed spec, even if the length remains sixteen. -/
theorem random_reset_rejects_substitution (bad : Bytes)
    (hne : bad ≠ (List.range 16).map byte) :
    ¬ QuicEndpointObligations counting (engine counting .simple .random)
      (replaceResetOutput (quic counting .simple .random) bad) := by
  intro obligations
  let cid := counting.window Examples.zeroSeed 0 cidLength
  have hlen : cid.length = cidLength := Generator.length_window _ _ _ _
  obtain ⟨before, after, hd, hs, -⟩ :=
    run_statelessReset_random counting .simple Examples.zeroSeed cid hlen
  let t := (fill counting (row0 counting .simple Examples.zeroSeed).stream 16).1
  have ht : t = (List.range 16).map byte := by
    simp [t, fill, row0, Stream.new, counting_window]
  have hr := (run_open counting .simple .random Examples.zeroSeed (by decide)).2
  have hb : (engine counting .simple .random).Reachable Examples.zeroSeed before :=
    .next hr (Next.draw (.resetToken cid) 0 _ hd)
  have hbad : (replaceResetOutput (quic counting .simple .random) bad).statelessReset
      before cid = some (bad, after) := by
    change ((quic counting .simple .random).statelessReset before cid).map _ = _
    rw [hs]; rfl
  have supplied := (obligations.statelessReset_spec _ _ _ _ _ hb hbad).2.2.2.1 rfl
  obtain ⟨k, r, hk, hm⟩ := supplied.1
  dsimp only [replaceResetOutput, quic] at hk hm hd
  obtain ⟨r0, s', hrow, -, -, he⟩ := rowStep_some hd
  rw [opened_row] at hrow
  cases hrow
  simp only [he, afterDraw, Function.update_apply] at hk
  split_ifs at hk with hzero
  · cases hk
    have heq : bad = t := by simpa [Call.spec, hlen, row0, t] using hm
    exact hne (heq.trans ht)
  · simp [opened, hzero] at hk

/-- Both bad outputs passed the old field; both are rejected now. The
second has the correct length, so identity is checked independently. -/
theorem random_reset_bad_outputs :
    OldResetObligation counting (engine counting .simple .random)
      (replaceResetOutput (quic counting .simple .random) []) ∧
    OldResetObligation counting (engine counting .simple .random)
      (replaceResetOutput (quic counting .simple .random) (List.replicate 16 (byte 0))) ∧
    ¬ QuicEndpointObligations counting (engine counting .simple .random)
      (replaceResetOutput (quic counting .simple .random) []) ∧
    ¬ QuicEndpointObligations counting (engine counting .simple .random)
      (replaceResetOutput (quic counting .simple .random) (List.replicate 16 (byte 0))) := by
  exact ⟨old_random_reset_accepts_any_output _, old_random_reset_accepts_any_output _,
    random_reset_rejects_substitution _ (by decide), random_reset_rejects_substitution _ (by decide)⟩

#print axioms token_capacity
#print axioms token_storage_bounded
#print axioms reset_refused_at_capacity
#print axioms tokens_supplied
#print axioms old_random_reset_accepts_any_output
#print axioms random_reset_rejects_substitution
#print axioms random_reset_bad_outputs
#print axioms unbounded_before
#print axioms counting_space
#print axioms unbounded_before_counting
#print axioms refused_at_capacity
#print axioms record_capacity
#print axioms close_removes_row
#print axioms run_close
#print axioms run_reset_delivery
#print axioms run_statelessReset_random
#print axioms run_resolver_simple
#print axioms satisfiable
#print axioms ports_satisfiable
#print axioms table_fits
#print axioms run_stream
#print axioms run_iss
#print axioms run_open
#print axioms run_draws
#print axioms run_statelessReset
#print axioms run_select_hashed
#print axioms run_select_randomIncrements
#print axioms run_resolver
#print axioms run_two_cids

end EntropySpec.Satisfiable
