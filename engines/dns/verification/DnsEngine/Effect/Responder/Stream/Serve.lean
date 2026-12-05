import FictionetEngineDns

/-! # `responder::stream::serve`, the one place proofs read it

`serve` answers the DNS messages framed in a TCP stream (RFC 7766 section 8),
one after another: it parses the next framed message from where it is,
answers it over TCP (`Server::answer`) and writes a framed reply after the
replies so far. It stops at a message not yet whole, a reply that does not
fit, an answer that needs more of the stream, or after `len stream + 1`
messages. `Serves` is that walk; `serve_effect` is the only proof that reads
the loop. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace DnsEffect.Responder.Stream

private theorem bind_eq_ok {α β : Type} {m : Result α} {f : α → Result β} {y : β} :
    Aeneas.Std.bind m f = ok y ↔ ∃ x, m = ok x ∧ f x = ok y := by
  constructor
  · intro h
    cases hm : m with
    | ret x => rw [hm, bind_ok] at h; exact ⟨x, rfl, h⟩
    | vis e k =>
      rw [hm, bind_vis] at h
      have h1 : (ok y : Result β) ⦃ fun _ => True ⦄ := by simp
      rw [← h] at h1; simp at h1
    | div =>
      rw [hm, bind_div] at h
      have h1 : (ok y : Result β) ⦃ fun _ => True ⦄ := by simp
      rw [← h] at h1; simp at h1
  · rintro ⟨x, hm, hf⟩
    rw [hm, bind_ok, hf]
private theorem ok_of_spec {α : Type _} {m : Result α} {P : α → Prop} (h : m ⦃ P ⦄) :
    ∃ v, m = ok v ∧ P v := by
  cases m <;> simp_all
private theorem add_iff (a b r : Std.Usize) : a + b = ok r ↔ r.val = a.val + b.val := by
  constructor
  · intro e
    have h := UScalar.add_equiv a b
    rw [e] at h
    simp at h
    exact h.2.1
  · intro e
    obtain ⟨z, hz, hzv⟩ := ok_of_spec (UScalar.add_spec (x := a) (y := b) (by scalar_tac))
    rw [hz, UScalar.eq_of_val_eq (show z.val = r.val by omega)]

section
variable {M Z R B O S X : Type}

/-- The loop's state between messages. -/
structure ServeState (M Z R B O S X : Type) where
  server : responder.Server M Z R B O S X
  out : Slice Std.U8
  buffer : Slice Std.U8
  consumed : Std.Usize
  written : Std.Usize

/-- The state as the loop answers it, with what it missed. -/
def ServeState.tuple (s : ServeState M Z R B O S X) (missing : Option Std.Usize) :
    Std.Usize × Std.Usize × Option Std.Usize × responder.Server M Z R B O S X × Slice Std.U8 ×
      Slice Std.U8 :=
  (s.consumed, s.written, missing, s.server, s.out, s.buffer)

/-- The state `serve` starts in. -/
def start (server : responder.Server M Z R B O S X) (out buffer : Slice Std.U8) :
    ServeState M Z R B O S X :=
  { server, out, buffer, consumed := 0#usize, written := 0#usize }

/-- The framed message at `at_` of the stream: `sm`, `taken` octets with its
two length octets. -/
inductive Framed (stream : Slice Std.U8) (at_ : Std.Usize) :
    fictionet_proto_dns.dns_framing.StreamMessage → Std.Usize → Prop
  | parse {rest tail : Slice Std.U8} {sm : fictionet_proto_dns.dns_framing.StreamMessage}
      {taken : Std.Usize}
      (slice : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8)
        stream { start := at_ } = ok rest)
      (parsed : fictionet_proto_dns.dns_framing.StreamMessage.parse rest = ok (some (sm, tail)))
      (size : taken.val = sm.message.length + 2) : Framed stream at_ sm taken

/-- The walk of `serve`'s loop from `st` at message `turn` to `fin`, with
what it missed. -/
inductive Serves (mem : responder.Memory M Z R B O S X) (stream : Slice Std.U8)
    (ask : responder.Ask) :
    ServeState M Z R B O S X → Std.Usize → ServeState M Z R B O S X → Option Std.Usize → Prop
  /-- More messages than the stream has octets, and one: the loop stops. -/
  | spent {st : ServeState M Z R B O S X} {turn : Std.Usize} (over : stream.length < turn.val) :
      Serves mem stream ask st turn st none
  /-- No whole framed message at the position: the loop stops. -/
  | incomplete {st : ServeState M Z R B O S X} {turn : Std.Usize} {rest : Slice Std.U8}
      (within : turn.val ≤ stream.length)
      (slice : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8)
        stream { start := st.consumed } = ok rest)
      (parsed : fictionet_proto_dns.dns_framing.StreamMessage.parse rest = ok none) :
      Serves mem stream ask st turn st none
  /-- A message answered with nothing: the loop goes on after it. -/
  | dropped {st fin : ServeState M Z R B O S X} {turn turn1 taken consumed1 : Std.Usize}
      {sm : fictionet_proto_dns.dns_framing.StreamMessage} {server1 : responder.Server M Z R B O S X}
      {buffer1 : Slice Std.U8} {missing : Option Std.Usize}
      (within : turn.val ≤ stream.length) (framed : Framed stream st.consumed sm taken)
      (answered : responder.resolve.Server.answer mem st.server responder.Transport.Tcp sm.message
        st.buffer ask = ok (responder.Outcome.Dropped, server1, buffer1))
      (moved : consumed1.val = st.consumed.val + taken.val) (next : turn1.val = turn.val + 1)
      (rest : Serves mem stream ask
        { st with server := server1, buffer := buffer1, consumed := consumed1 } turn1 fin missing) :
      Serves mem stream ask st turn fin missing
  /-- A message answered with a reply, written framed after the replies so
  far: the loop goes on after it. -/
  | replied {st fin : ServeState M Z R B O S X} {turn turn1 taken consumed1 written1 length n : Std.Usize}
      {sm reply : fictionet_proto_dns.dns_framing.StreamMessage}
      {server1 : responder.Server M Z R B O S X} {buffer1 s1 s2 : Slice Std.U8}
      {back : Slice Std.U8 → Slice Std.U8} {missing : Option Std.Usize}
      (within : turn.val ≤ stream.length) (framed : Framed stream st.consumed sm taken)
      (answered : responder.resolve.Server.answer mem st.server responder.Transport.Tcp sm.message
        st.buffer ask = ok (responder.Outcome.Reply length, server1, buffer1))
      (sliced : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)
        buffer1 { «end» := length } = ok reply.message)
      (view : core.slice.index.Slice.index_mut
        (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) st.out { start := st.written } =
          ok (s1, back))
      (wrote : fictionet_proto_dns.dns_framing.StreamMessage.write_to_prefix reply s1 =
        ok (core.result.Result.Ok n, s2))
      (advanced : written1.val = st.written.val + n.val)
      (moved : consumed1.val = st.consumed.val + taken.val) (next : turn1.val = turn.val + 1)
      (rest : Serves mem stream ask
        { st with
          server := server1, out := back s2, buffer := buffer1, consumed := consumed1,
          written := written1 } turn1 fin missing) :
      Serves mem stream ask st turn fin missing
  /-- A reply that does not fit after the replies so far: the loop stops. -/
  | unwritten {st : ServeState M Z R B O S X} {turn taken length : Std.Usize}
      {sm reply : fictionet_proto_dns.dns_framing.StreamMessage}
      {server1 : responder.Server M Z R B O S X} {buffer1 s1 s2 : Slice Std.U8}
      {back : Slice Std.U8 → Slice Std.U8} {flaw : fictionet_codec.error.Flaw}
      (within : turn.val ≤ stream.length) (framed : Framed stream st.consumed sm taken)
      (answered : responder.resolve.Server.answer mem st.server responder.Transport.Tcp sm.message
        st.buffer ask = ok (responder.Outcome.Reply length, server1, buffer1))
      (sliced : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)
        buffer1 { «end» := length } = ok reply.message)
      (view : core.slice.index.Slice.index_mut
        (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) st.out { start := st.written } =
          ok (s1, back))
      (wrote : fictionet_proto_dns.dns_framing.StreamMessage.write_to_prefix reply s1 =
        ok (core.result.Result.Err flaw, s2)) :
      Serves mem stream ask st turn { st with server := server1, out := back s2, buffer := buffer1 }
        none
  /-- An answer that needs more of the stream: the loop stops and says how much. -/
  | wanting {st : ServeState M Z R B O S X} {turn taken length : Std.Usize}
      {sm : fictionet_proto_dns.dns_framing.StreamMessage}
      {server1 : responder.Server M Z R B O S X} {buffer1 : Slice Std.U8}
      (within : turn.val ≤ stream.length) (framed : Framed stream st.consumed sm taken)
      (answered : responder.resolve.Server.answer mem st.server responder.Transport.Tcp sm.message
        st.buffer ask = ok (responder.Outcome.Missing length, server1, buffer1)) :
      Serves mem stream ask st turn { st with server := server1, buffer := buffer1 } (some length)

private theorem tuple_inj {s t : ServeState M Z R B O S X} {a b : Option Std.Usize}
    (h : s.tuple a = t.tuple b) : s = t ∧ a = b := by
  cases s; cases t
  simp only [ServeState.tuple, Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  obtain ⟨h4, h5, h6⟩ := h4
  subst h1 h2 h3 h4 h5 h6
  exact ⟨rfl, rfl⟩

private theorem loop_iff (mem : responder.Memory M Z R B O S X) (stream : Slice Std.U8)
    (ask : responder.Ask) :
    ∀ (n : Nat) (st : ServeState M Z R B O S X) (turn : Std.Usize),
      stream.length + 1 - turn.val = n → ∀ (fin : ServeState M Z R B O S X) (missing : Option Std.Usize),
        responder.stream.serve_loop mem st.server stream st.out st.buffer ask st.consumed st.written
          turn = ok (fin.tuple missing) ↔ Serves mem stream ask st turn fin missing := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro st turn hn fin missing
  unfold responder.stream.serve_loop
  by_cases hin : turn ≤ Slice.len stream
  · have within : turn.val ≤ stream.length := by scalar_tac
    simp only [hin, ↓reduceIte]
    constructor
    · intro e
      obtain ⟨rest, hrest, e⟩ := bind_eq_ok.mp e
      obtain ⟨o, ho, e⟩ := bind_eq_ok.mp e
      cases o with
      | none =>
        obtain ⟨h1, h2⟩ := tuple_inj (s := st) (a := none) (Eq.mp ok.injEq e)
        subst h1 h2
        exact .incomplete within hrest ho
      | some p =>
        obtain ⟨sm, tail⟩ := p
        simp only [] at e
        obtain ⟨taken, htaken, e⟩ := bind_eq_ok.mp e
        obtain ⟨⟨o1, ⟨server1, buffer1⟩⟩, hans, e⟩ := bind_eq_ok.mp e
        have framed : Framed stream st.consumed sm taken :=
          .parse hrest ho (by have := (add_iff _ _ _).mp htaken; simpa using this)
        cases o1 with
        | Dropped =>
          obtain ⟨c1, hc1, e⟩ := bind_eq_ok.mp e
          obtain ⟨t1, ht1, e⟩ := bind_eq_ok.mp e
          exact .dropped within framed hans ((add_iff _ _ _).mp hc1)
            (by have := (add_iff _ _ _).mp ht1; simpa using this)
            ((ih (stream.length + 1 - t1.val) (by have := (add_iff _ _ _).mp ht1; simp at this; omega)
              { st with server := server1, buffer := buffer1, consumed := c1 } t1 rfl fin missing).mp e)
        | Reply length =>
          obtain ⟨s, hs, e⟩ := bind_eq_ok.mp e
          obtain ⟨⟨s1, back⟩, hview, e⟩ := bind_eq_ok.mp e
          obtain ⟨⟨r, s2⟩, hwrote, e⟩ := bind_eq_ok.mp e
          cases r with
          | Ok k =>
            obtain ⟨w1, hw1, e⟩ := bind_eq_ok.mp e
            obtain ⟨c1, hc1, e⟩ := bind_eq_ok.mp e
            obtain ⟨t1, ht1, e⟩ := bind_eq_ok.mp e
            exact .replied (reply := fictionet_proto_dns.dns_framing.StreamMessage.mk s) within framed hans hs hview hwrote
              ((add_iff _ _ _).mp hw1) ((add_iff _ _ _).mp hc1)
              (by have := (add_iff _ _ _).mp ht1; simpa using this)
              ((ih (stream.length + 1 - t1.val)
                (by have := (add_iff _ _ _).mp ht1; simp at this; omega)
                { st with
                  server := server1, out := back s2, buffer := buffer1, consumed := c1,
                  written := w1 } t1 rfl fin missing).mp e)
          | Err flaw =>
            obtain ⟨h1, h2⟩ := tuple_inj
              (s := { st with server := server1, out := back s2, buffer := buffer1 }) (a := none)
              (Eq.mp ok.injEq e)
            subst h1 h2
            exact .unwritten (reply := fictionet_proto_dns.dns_framing.StreamMessage.mk s) within framed hans hs hview hwrote
        | Missing length =>
          obtain ⟨h1, h2⟩ := tuple_inj
            (s := { st with server := server1, buffer := buffer1 }) (a := some length)
            (Eq.mp ok.injEq e)
          subst h1 h2
          exact .wanting within framed hans
    · intro w
      cases w with
      | spent over => exact absurd over (by omega)
      | incomplete _ slice parsed =>
        refine bind_eq_ok.mpr ⟨_, slice, ?_⟩
        exact bind_eq_ok.mpr ⟨none, parsed, rfl⟩
      | @dropped _ _ _ turn1 taken consumed1 sm server1 buffer1 _ _ framed answered moved next rest =>
        cases framed with
        | @parse rest' tail _ _ slice parsed size =>
        refine bind_eq_ok.mpr ⟨_, slice, ?_⟩
        refine bind_eq_ok.mpr ⟨some (sm, tail), parsed, ?_⟩
        refine bind_eq_ok.mpr ⟨taken, (add_iff _ _ _).mpr (by rw [size]; simp), ?_⟩
        refine bind_eq_ok.mpr ⟨_, answered, ?_⟩
        refine bind_eq_ok.mpr ⟨consumed1, (add_iff _ _ _).mpr moved, ?_⟩
        refine bind_eq_ok.mpr ⟨turn1, (add_iff _ _ _).mpr (by rw [next]; rfl), ?_⟩
        exact (ih (stream.length + 1 - turn1.val) (by omega) _ turn1 rfl _ _).mpr rest
      | @replied _ _ _ turn1 taken consumed1 written1 length k sm reply server1 buffer1 s1 s2 back _
          _ framed answered sliced view wrote advanced moved next rest =>
        cases framed with
        | @parse rest' tail _ _ slice parsed size =>
        refine bind_eq_ok.mpr ⟨_, slice, ?_⟩
        refine bind_eq_ok.mpr ⟨some (sm, tail), parsed, ?_⟩
        refine bind_eq_ok.mpr ⟨taken, (add_iff _ _ _).mpr (by rw [size]; simp), ?_⟩
        refine bind_eq_ok.mpr ⟨_, answered, ?_⟩
        refine bind_eq_ok.mpr ⟨_, sliced, ?_⟩
        refine bind_eq_ok.mpr ⟨_, view, ?_⟩
        refine bind_eq_ok.mpr ⟨_, wrote, ?_⟩
        refine bind_eq_ok.mpr ⟨written1, (add_iff _ _ _).mpr advanced, ?_⟩
        refine bind_eq_ok.mpr ⟨consumed1, (add_iff _ _ _).mpr moved, ?_⟩
        refine bind_eq_ok.mpr ⟨turn1, (add_iff _ _ _).mpr (by rw [next]; rfl), ?_⟩
        exact (ih (stream.length + 1 - turn1.val) (by omega) _ turn1 rfl _ _).mpr rest
      | @unwritten _ _ taken length sm reply server1 buffer1 s1 s2 back flaw _ framed answered
          sliced view wrote =>
        cases framed with
        | @parse rest' tail _ _ slice parsed size =>
        refine bind_eq_ok.mpr ⟨_, slice, ?_⟩
        refine bind_eq_ok.mpr ⟨some (sm, tail), parsed, ?_⟩
        refine bind_eq_ok.mpr ⟨taken, (add_iff _ _ _).mpr (by rw [size]; simp), ?_⟩
        refine bind_eq_ok.mpr ⟨_, answered, ?_⟩
        refine bind_eq_ok.mpr ⟨_, sliced, ?_⟩
        refine bind_eq_ok.mpr ⟨_, view, ?_⟩
        exact bind_eq_ok.mpr ⟨_, wrote, rfl⟩
      | @wanting _ _ taken length sm server1 buffer1 _ framed answered =>
        cases framed with
        | @parse rest' tail _ _ slice parsed size =>
        refine bind_eq_ok.mpr ⟨_, slice, ?_⟩
        refine bind_eq_ok.mpr ⟨some (sm, tail), parsed, ?_⟩
        refine bind_eq_ok.mpr ⟨taken, (add_iff _ _ _).mpr (by rw [size]; simp), ?_⟩
        exact bind_eq_ok.mpr ⟨_, answered, rfl⟩
  · have over : stream.length < turn.val := by scalar_tac
    simp only [hin, ↓reduceIte, ok.injEq]
    constructor
    · intro e
      obtain ⟨h1, h2⟩ := tuple_inj (s := st) (a := none) e
      subst h1 h2
      exact .spent over
    · intro w
      cases w with
      | spent _ => rfl
      | incomplete within => omega
      | dropped within => omega
      | replied within => omega
      | unwritten within => omega
      | wanting within => omega

/-- What `serve` answers: the walk from the start of the stream, and the
octets consumed, the octets written and what was missed. -/
inductive Serve (mem : responder.Memory M Z R B O S X) (server : responder.Server M Z R B O S X)
    (stream out buffer : Slice Std.U8) (ask : responder.Ask) :
    responder.stream.Served × responder.Server M Z R B O S X × Slice Std.U8 × Slice Std.U8 → Prop
  | run {fin : ServeState M Z R B O S X} {missing : Option Std.Usize}
      {served : responder.stream.Served}
      (walk : Serves mem stream ask (start server out buffer) 0#usize fin missing)
      (consumed : served.consumed = fin.consumed) (written : served.written = fin.written)
      (missed : served.missing = missing) :
      Serve mem server stream out buffer ask (served, fin.server, fin.out, fin.buffer)

/-- The effect lemma of `stream::serve`. -/
theorem serve_effect (mem : responder.Memory M Z R B O S X) (server : responder.Server M Z R B O S X)
    (stream out buffer : Slice Std.U8) (ask : responder.Ask)
    (r : responder.stream.Served × responder.Server M Z R B O S X × Slice Std.U8 × Slice Std.U8) :
    responder.stream.serve mem server stream out buffer ask = ok r ↔
      Serve mem server stream out buffer ask r := by
  constructor
  · intro e
    unfold responder.stream.serve at e
    obtain ⟨res, hl, e⟩ := bind_eq_ok.mp e
    obtain ⟨c, res⟩ := res
    obtain ⟨w, res⟩ := res
    obtain ⟨o, res⟩ := res
    obtain ⟨server1, res⟩ := res
    obtain ⟨out1, buffer1⟩ := res
    have e2 := Eq.mp ok.injEq e
    subst e2
    have walk := (loop_iff mem stream ask _ (start server out buffer) 0#usize rfl
      { server := server1, out := out1, buffer := buffer1, consumed := c, written := w } o).mp hl
    exact .run walk rfl rfl rfl
  · intro w
    cases w with
    | @run fin missing served walk consumed written missed =>
    unfold responder.stream.serve
    have hl := (loop_iff mem stream ask _ (start server out buffer) 0#usize rfl fin missing).mpr walk
    simp only [start, ServeState.tuple] at hl
    simp only [hl, bind_ok]
    cases served
    simp_all

end

end DnsEffect.Responder.Stream
