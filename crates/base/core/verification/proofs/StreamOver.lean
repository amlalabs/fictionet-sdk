module
public import Aeneas
@[expose] public section

/-! # An engine over one stream's calls

Application engines are machines with no I/O. One that runs on one stream
reaches it through the streams interface (`crates/interfaces/streams`): the octets
ready to read, read where they sit (`InPlace::readable`), RECEIVE of those
it took, octets written in the free room of the send buffer
(`InPlace::writable_front_mut`) and SEND of their count, CLOSE and ABORT
(`Calls::call`), and STATUS (`InPlace::status`). This file says, with
nothing about any protocol, what a provider of those calls promises, and
joins an engine's theorem to a provider's by that promise alone.

**What crossed (`Op`).** Each call a provider took on an end of the stream,
read as what it did to the stream: RECEIVE of the octets the caller read
at the front of the ready octets, SEND of the octets it wrote in the free
room, CLOSE, ABORT, and the end of the receiving direction, as STATUS shows
it with nothing ready. A provider's log is the calls of its two ends in the
order they were taken (`List (Side × Op)`); `atEnd e` is end `e`'s part.

**The promise (`Delivers`).** For the direction from end `w` to end `r`:
in order, with nothing lost and nothing twice, the octets `r` takes at each
RECEIVE are the next octets `w` sent (`inOrder`); the end shows at `r` only
after `w` closed and `r` took every octet `w` sent (`ended`); after its
CLOSE, `w` sends no octet (`closed`). `Delivers.received_prefix`: what `r`
took is a prefix of what `w` sent; `Delivers.received_whole`: once the end
showed, all of it.

**The two theorems and the join.** A provider keeps the promise
(`Keeps`): in every state its run reaches, the log of its two ends delivers
both ways. An engine at end `e` meets its own spec `Ok` over the stream
(`MeetsOver`): in every state its run reaches, with the calls it made, every
log of the two ends that has those calls at `e` and delivers both ways is
one `Ok` allows. Neither names the other: the engine's theorem holds over
any provider that keeps the promise, the provider's over any user of its
calls. `over` joins them: when the engine's calls are the calls the
provider took at that end (`Joined`), every state the joint run reaches is
one `Ok` allows over the provider's own log. `over_both` does the same for
an engine at each end.

A provider's reached states are any relation on its states and its log:
a test pipe's own runs (`crates/interfaces/streams/verification/proofs/StreamsProofs/Top/Pipe.lean`),
or a TCP connection between two hosts whose stacks are reached as
`iface_reach_joined` (`LayerJoin.lean`) says, each layer's log allowed by
its own RFC spec. No lemma relates the engine's RFC spec to the provider's:
the promise is the only thing between them. -/

open Aeneas Aeneas.Std

namespace Machines
namespace Streams

/-! ## What crossed -/

/-- The two ends of one stream. -/
inductive Side where
  | a
  | b
deriving DecidableEq

/-- The other end. -/
def Side.other : Side → Side
  | .a => .b
  | .b => .a

/-- What a call a provider took on one end did to the stream.
* `receive octets`: RECEIVE of the first `octets.length` ready octets, which
  the caller read where they sat at the front of the ready octets: `octets`
  (RFC 9293 3.9.1.3).
* `send octets`: SEND of `octets`, which the caller wrote at the front of
  the free room of the send buffer (RFC 9293 3.9.1.2).
* `close`: CLOSE, "I have no more to send" (RFC 9293 3.9.1.4).
* `abort`: ABORT (RFC 9293 3.9.1.6).
* `ended`: STATUS showed the receiving direction ended, with no octet
  ready. -/
inductive Op where
  | receive (octets : List U8)
  | send (octets : List U8)
  | close
  | abort
  | ended

/-- The calls end `e` made, in the order they were taken. -/
def atEnd (e : Side) (log : List (Side × Op)) : List Op :=
  log.filterMap fun x => if x.1 = e then some x.2 else none

/-- The octets taken by RECEIVE, in order. -/
def received (ops : List Op) : List U8 :=
  ops.flatMap fun
    | .receive o => o
    | _ => []

/-- The octets given by SEND, in order. -/
def sent (ops : List Op) : List U8 :=
  ops.flatMap fun
    | .send o => o
    | _ => []

/-- The end gave CLOSE. -/
def Closed (ops : List Op) : Prop := Op.close ∈ ops

/-! ## The promise -/

/-- The stream from end `w` to end `r`, over the calls of both ends in the
order they were taken, keeps its promise: in order, with nothing lost and
nothing twice. -/
structure Delivers (log : List (Side × Op)) (w r : Side) : Prop where
  /-- At every RECEIVE, the octets `r` took are the next octets `w` sent:
  what `r` took before, then these, is a prefix of what `w` had sent. -/
  inOrder : ∀ pre o post, log = pre ++ (r, .receive o) :: post →
    received (atEnd r pre) ++ o <+: sent (atEnd w pre)
  /-- The end shows at `r` only after `w` closed and `r` took every octet
  `w` sent. -/
  ended : ∀ pre post, log = pre ++ (r, .ended) :: post →
    Closed (atEnd w pre) ∧ received (atEnd r pre) = sent (atEnd w pre)
  /-- After its CLOSE, `w` sends no octet. -/
  closed : ∀ pre o post, log = pre ++ (w, .send o) :: post → Closed (atEnd w pre) → o = []

section Facts

variable {log : List (Side × Op)} {w r : Side}

@[simp] theorem atEnd_nil (e : Side) : atEnd e [] = [] := rfl

theorem atEnd_append (e : Side) (l₁ l₂ : List (Side × Op)) :
    atEnd e (l₁ ++ l₂) = atEnd e l₁ ++ atEnd e l₂ := by
  simp [atEnd, List.filterMap_append]

theorem atEnd_snoc (e d : Side) (x : Op) (l : List (Side × Op)) :
    atEnd e (l ++ [(d, x)]) = atEnd e l ++ (if d = e then [x] else []) := by
  by_cases h : d = e <;> simp [atEnd, List.filterMap_append, h]

@[simp] theorem received_append (a b : List Op) : received (a ++ b) = received a ++ received b := by
  simp [received]

@[simp] theorem sent_append (a b : List Op) : sent (a ++ b) = sent a ++ sent b := by
  simp [sent]

@[simp] theorem received_nil : received [] = [] := rfl
@[simp] theorem sent_nil : sent [] = [] := rfl
@[simp] theorem received_receive (o : List U8) : received [.receive o] = o := by simp [received]
@[simp] theorem sent_receive (o : List U8) : sent [.receive o] = [] := by simp [sent]
@[simp] theorem received_send (o : List U8) : received [.send o] = [] := by simp [received]
@[simp] theorem sent_send (o : List U8) : sent [.send o] = o := by simp [sent]
@[simp] theorem received_close : received [.close] = [] := rfl
@[simp] theorem sent_close : sent [.close] = [] := rfl
@[simp] theorem received_abort : received [.abort] = [] := rfl
@[simp] theorem sent_abort : sent [.abort] = [] := rfl
@[simp] theorem received_ended : received [.ended] = [] := rfl
@[simp] theorem sent_ended : sent [.ended] = [] := rfl

theorem Delivers.of_append {l post : List (Side × Op)} (d : Delivers (l ++ post) w r) :
    Delivers l w r where
  inOrder pre o post' e := d.inOrder pre o (post' ++ post) (by simp [e])
  ended pre post' e := d.ended pre (post' ++ post) (by simp [e])
  closed pre o post' e := d.closed pre o (post' ++ post) (by simp [e])

/-- What `r` took is a prefix of what `w` sent: in order, nothing lost,
nothing twice. -/
theorem Delivers.received_prefix (d : Delivers log w r) :
    received (atEnd r log) <+: sent (atEnd w log) := by
  induction log using List.reverseRecOn with
  | nil => simp
  | append_singleton l x ih =>
    have ih := ih d.of_append
    obtain ⟨e, op⟩ := x
    rw [atEnd_snoc, atEnd_snoc]
    by_cases her : e = r
    · subst her
      by_cases hw : e = w
      · subst hw
        cases op with
        | receive o => simpa using d.inOrder l o [] rfl
        | send o => simpa using ih.trans (List.prefix_append _ o)
        | close | abort | ended => simpa using ih
      · cases op with
        | receive o => simpa [hw] using d.inOrder l o [] rfl
        | _ => simpa [hw] using ih
    · by_cases hw : e = w
      · subst hw
        cases op with
        | send o => simpa [her] using ih.trans (List.prefix_append _ o)
        | _ => simpa [her] using ih
      · simpa [her, hw] using ih

/-- Once the end showed at `r`, `r` took every octet `w` sent. -/
theorem Delivers.received_whole (d : Delivers log w r) (hend : (r, Op.ended) ∈ log) :
    received (atEnd r log) = sent (atEnd w log) := by
  obtain ⟨pre, post, rfl⟩ := List.append_of_mem hend
  obtain ⟨hc, heq⟩ := d.ended pre post rfl
  -- After the end, `w` sends no octet.
  have hs : ∀ post', post' <+: post →
      sent (atEnd w (pre ++ (r, .ended) :: post')) = sent (atEnd w pre) := by
    intro post' hp
    induction post' using List.reverseRecOn with
    | nil =>
      rw [show pre ++ [(r, Op.ended)] = pre ++ [(r, Op.ended)] from rfl, atEnd_snoc]
      split <;> simp
    | append_singleton l x ih =>
      have ih := ih ((List.prefix_append l [x]).trans hp)
      obtain ⟨e, op⟩ := x
      obtain ⟨t, ht⟩ := hp
      have hlog : pre ++ (r, Op.ended) :: post = (pre ++ (r, Op.ended) :: l) ++ (e, op) :: t := by
        rw [← ht]; simp
      have hsplit : pre ++ (r, Op.ended) :: (l ++ [(e, op)]) =
          (pre ++ (r, Op.ended) :: l) ++ [(e, op)] := by simp
      rw [hsplit, atEnd_snoc, sent_append, ih]
      by_cases he : e = w
      · subst he
        cases op with
        | send o =>
          have hcl : Closed (atEnd e (pre ++ (r, Op.ended) :: l)) := by
            simp only [Closed, atEnd_append, List.mem_append]; exact Or.inl hc
          have := d.closed _ o t hlog hcl
          subst this
          simp
        | _ => simp
      · simp [he]
  have hp := d.received_prefix
  have hs' := hs post (List.prefix_refl _)
  rw [hs'] at hp ⊢
  have hr : received (atEnd r pre) <+: received (atEnd r (pre ++ (r, .ended) :: post)) := by
    simp only [atEnd_append, received_append]
    exact List.prefix_append _ _
  rw [heq] at hr
  exact (hp.eq_of_length (le_antisymm hp.length_le hr.length_le))

end Facts

/-! ## The two theorems and the join -/

/-- A provider keeps the promise: in every state its run reaches
(`Reached p log`: `p` reached with `log` the calls its two ends took, in
order), the stream delivers both ways. -/
def Keeps {P : Type} (Reached : P → List (Side × Op) → Prop) : Prop :=
  ∀ p log, Reached p log → Delivers log .a .b ∧ Delivers log .b .a

/-- An engine at end `e` meets `Ok` over a stream that keeps the promise:
in every state its run reaches (`Reached s ops`: `s` reached with `ops` the
calls it made, in order), every log of the two ends whose calls at `e` are
`ops`, and that delivers both ways, is one `Ok` allows. -/
def MeetsOver {E : Type} (e : Side) (Reached : E → List Op → Prop)
    (Ok : E → List (Side × Op) → Prop) : Prop :=
  ∀ s ops, Reached s ops → ∀ log, atEnd e log = ops →
    Delivers log e.other e → Delivers log e e.other → Ok s log

/-- An engine at end `e` and a provider joined by calls: in every joint
state the run reaches, the provider's state is reached with some log of its
two ends, and the engine's state is reached with exactly the calls that log
has at `e`. -/
def Joined {J E P : Type} (e : Side) (eng : J → E) (prov : J → P) (RunJ : J → Prop)
    (ReachedE : E → List Op → Prop) (ReachedP : P → List (Side × Op) → Prop) : Prop :=
  ∀ j, RunJ j → ∃ log, ReachedP (prov j) log ∧ ReachedE (eng j) (atEnd e log)

theorem Side.other_ne (e : Side) : e.other ≠ e := by cases e <;> simp [Side.other]

theorem Side.delivers_both {log : List (Side × Op)} (e : Side)
    (h : Delivers log .a .b ∧ Delivers log .b .a) :
    Delivers log e.other e ∧ Delivers log e e.other := by
  cases e
  · exact ⟨h.2, h.1⟩
  · exact ⟨h.1, h.2⟩

/-- The engine's theorem over the promise and the provider's that it keeps
it give the engine over that provider: every state the joint run reaches is
one `Ok` allows, over the log of what the provider's two ends took, which
delivers both ways. -/
theorem over {J E P : Type} {e : Side} {eng : J → E} {prov : J → P} {RunJ : J → Prop}
    {ReachedE : E → List Op → Prop} {ReachedP : P → List (Side × Op) → Prop}
    {Ok : E → List (Side × Op) → Prop}
    (engine : MeetsOver e ReachedE Ok) (provider : Keeps ReachedP)
    (joined : Joined e eng prov RunJ ReachedE ReachedP) :
    ∀ j, RunJ j → ∃ log, ReachedP (prov j) log ∧ Ok (eng j) log ∧
      Delivers log .a .b ∧ Delivers log .b .a := by
  intro j hj
  obtain ⟨log, hp, he⟩ := joined j hj
  have hk := provider _ _ hp
  have hd := Side.delivers_both e hk
  exact ⟨log, hp, engine _ _ he log rfl hd.1 hd.2, hk⟩

/-- An engine at each end of one provider's stream, each meeting its own
spec over the promise: every state the joint run reaches is one both specs
allow, over the one log of what the provider's two ends took. -/
theorem over_both {J E₁ E₂ P : Type} {eng₁ : J → E₁} {eng₂ : J → E₂} {prov : J → P}
    {RunJ : J → Prop} {Reached₁ : E₁ → List Op → Prop} {Reached₂ : E₂ → List Op → Prop}
    {ReachedP : P → List (Side × Op) → Prop}
    {Ok₁ : E₁ → List (Side × Op) → Prop} {Ok₂ : E₂ → List (Side × Op) → Prop}
    (engine₁ : MeetsOver .a Reached₁ Ok₁) (engine₂ : MeetsOver .b Reached₂ Ok₂)
    (provider : Keeps ReachedP)
    (joined : ∀ j, RunJ j → ∃ log, ReachedP (prov j) log ∧
      Reached₁ (eng₁ j) (atEnd .a log) ∧ Reached₂ (eng₂ j) (atEnd .b log)) :
    ∀ j, RunJ j → ∃ log, ReachedP (prov j) log ∧ Ok₁ (eng₁ j) log ∧ Ok₂ (eng₂ j) log ∧
      Delivers log .a .b ∧ Delivers log .b .a := by
  intro j hj
  obtain ⟨log, hp, h₁, h₂⟩ := joined j hj
  have hk := provider _ _ hp
  exact ⟨log, hp, engine₁ _ _ h₁ log rfl hk.2 hk.1, engine₂ _ _ h₂ log rfl hk.1 hk.2, hk⟩

end Streams
end Machines

#print axioms Machines.Streams.Delivers.received_prefix
#print axioms Machines.Streams.Delivers.received_whole
#print axioms Machines.Streams.over
#print axioms Machines.Streams.over_both
