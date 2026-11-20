import SshRefines.Kex
import SshRefines.Names
import SshRefines.Negotiate

/-! # Answering the peer's KEXDH_INIT (RFC 4253 section 8)

`kex_group_spec` and `kex_hash_spec`: the group and hash of the method the
engine reads from the negotiated name are the spec's (`SshSpec.groupPrime`,
`SshSpec.Kex.hash`). `dh_reply_spec`: the reply's values are the spec's, or
the exchange fails exactly when the spec's method or range checks fail (RFC
8268 section 4). `receive_dh_spec`: `engine.Ssh.receive_dh` is
`SshSpec.receiveDh` on the view. Two inputs call it: the peer's KEXDH_INIT
(`receive`) and our KEXINIT sent while the peer's value waits
(`sentEffects`, `flushTransport`).

The answer allocates the reply's byte strings and draws once, so it takes
the machine limits of owner decision 1 as named premises on the spec state
(`Dh.AnswerFits`): the draw counter stays below 2^64 and every byte string
the reply holds or hashes fits in memory. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_ssh

namespace SshRefines

open RingProofs View

variable {B N M A W : Type}

/-- RFC 4253 sections 8.1-8.2, RFC 9142 section 3.2.2: the engine's group for
a method has the spec's prime. -/
theorem kex_group_spec (k : world.Kex) :
    ∃ g, world.Kex.group k = ok g ∧ groupPrime g = SshSpec.groupPrime (kexMethod k) := by
  cases k <;> exact ⟨_, rfl, rfl⟩

/-- RFC 4253 sections 7.2, 8, RFC 8268 section 3: the engine's hash for a
method is the spec's. -/
theorem kex_hash_spec (k : world.Kex) :
    ∃ a, world.Kex.hash k = ok a ∧ hashAlg a = (kexMethod k).hash := by
  cases k <;> exact ⟨_, rfl, rfl⟩

theorem groupPrime_pos (k : SshSpec.Kex) : 1 ≤ SshSpec.groupPrime k := by
  cases k <;> unfold SshSpec.groupPrime
  · unfold Ssh.oakleyGroup2Prime; decide
  all_goals (unfold Ssh.oakleyGroup14Prime; decide)

theorem key_exchange_failed : u32 engine.KEY_EXCHANGE_FAILED = 3 := by
  simp only [engine.KEY_EXCHANGE_FAILED]; rfl

theorem protocol_error : u32 engine.PROTOCOL_ERROR = 2 := by
  simp only [engine.PROTOCOL_ERROR]; rfl

namespace Dh

/-! The values `SshSpec.receiveDh` computes for exchange `x` with
algorithms `n` and method `k`, from state `s`, for the peer's `e`, named one
by one. -/

variable (c : SshSpec.Config) (s : SshSpec.State) (x : SshSpec.Exchange) (n : Ssh.Negotiated)
  (k : SshSpec.Kex) (e : Int)

/-- The group's prime p. -/
def prime : Nat := SshSpec.groupPrime k

/-- Our private exponent y of this draw, for the group order (p - 1) / 2. -/
def secret : Nat := c.crypto.exponent c.connection s.randomIndex ((prime k - 1) / 2)

/-- Our public value f = 2^y mod p. -/
def ours : Nat := c.crypto.modPow 2 (secret c s k) (prime k)

/-- The shared secret K = e^y mod p. -/
def shared : Nat := c.crypto.modPow e.toNat (secret c s k) (prime k)

/-- Our host key blob for the negotiated algorithm. -/
def host : Ssh.Bytes := c.hostKey s.sendEpoch n.hostKey

/-- The exchange hash H, under the method's hash. -/
def hash : Ssh.Bytes :=
  c.crypto.hash k.hash
    (SshSpec.exchangeFields c s x (host c s n) e (ours c s k) (shared c s k e))

/-- The session identifier: the first exchange's H. -/
def session : Ssh.Bytes := s.sessionId.getD (hash c s x n k e)

/-- The signature of H. -/
def signature : Ssh.Bytes := c.crypto.sign n.hostKey (host c s n) (hash c s x n k e)

/-- RFC 8268 section 4: 1 < v < p - 1. -/
def InRange (v : Int) : Prop := 1 < v ∧ v < (prime k : Int) - 1

/-- The state after the answer: the session identifier, the draw, the keys
and the reply and NEWKEYS queued. -/
def answered : SshSpec.State :=
  { s with
    sessionId := some (session c s x n k e),
    randomIndex := s.randomIndex + 1,
    exchange := some { x with material := some (SshSpec.deriveMaterial c.crypto k.hash n
      (shared c s k e) (hash c s x n k e) (session c s x n k e)) },
    transportReady := s.transportReady ++
      [.kexdhReply (host c s n) (ours c s k) (signature c s x n k e), .newkeys] }

/-- `SshSpec.receiveDh` answers: the exchange has algorithms and the peer's
KEXINIT, no keys and no waiting value, our KEXINIT is sent, and the peer's
identification is known. -/
def Answers (x : SshSpec.Exchange) (n : Ssh.Negotiated) (v : Ssh.Ident) : Prop :=
  s.exchange = some x ∧ x.negotiated = some n ∧ x.material = none ∧ x.peer.isSome = true ∧
    x.pendingDh = none ∧ x.ownSent = true ∧ s.peerIdentification = some v

/-- Machine limits of an answer (owner decision 1): the draw counter stays
below 2^64, and the identification bodies, our KEXINIT payload, the host
key and the signature fit in memory. -/
def AnswerFits : Prop :=
  ∀ x n v, Answers s x n v → ∀ k, SshSpec.kexOf n.kex = some k →
    DrawFits s ∧ Fits (c.codec.identificationBody v) ∧
      Fits (c.codec.identificationBody c.identification) ∧ Fits (c.codec.kexPayload x.own) ∧
      Fits (host c s n) ∧ Fits (signature c s x n k e)

end Dh

/-- In range for the spec's Boolean test of our public value f, a natural
number. -/
theorem ours_range (p f : Nat) (hp : 1 ≤ p) :
    (f ≤ 1 || p - 1 ≤ f) = !decide (1 < (f : Int) ∧ (f : Int) < (p : Int) - 1) := by
  by_cases h1 : f ≤ 1 <;> by_cases h2 : p - 1 ≤ f <;> simp [h1, h2] <;> omega

/-- In range for the spec's Boolean test of the peer's e. -/
theorem peer_range (p : Nat) (e : Int) :
    (decide (e ≤ 1) || decide ((p : Int) - 1 ≤ e)) = !decide (1 < e ∧ e < (p : Int) - 1) := by
  by_cases h1 : e ≤ 1 <;> by_cases h2 : (p : Int) - 1 ≤ e <;> simp [h1, h2]
  all_goals omega

/-- The spec's answer, once its checks pass, is `Dh.answered`. -/
theorem receiveDh_answers (c : SshSpec.Config) (s : SshSpec.State) (x : SshSpec.Exchange)
    (n : Ssh.Negotiated) (v : Ssh.Ident) (k : SshSpec.Kex) (e : Int) (h : Dh.Answers s x n v)
    (hk : SshSpec.kexOf n.kex = some k)
    (he : Dh.InRange k e) (hf : Dh.InRange k (Dh.ours c s k)) :
    SshSpec.receiveDh c s e = Dh.answered c s x n k e := by
  obtain ⟨hx, hn, hm, hp, hd, ho, hv⟩ := h
  unfold Dh.InRange at he hf
  have hpn : x.peer.isNone = false := by
    cases hq : x.peer <;> simp_all
  have p1 := groupPrime_pos k
  have hE : (decide (e ≤ 1) || decide ((SshSpec.groupPrime k : Int) - 1 ≤ e)) = false := by
    simp only [Dh.prime] at he
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
    omega
  simp only [SshSpec.receiveDh, hx, hn, hm, hd, ho, hv, hpn, hk, Option.isSome_none,
    Bool.or_false, Bool.false_eq_true, ↓reduceIte, hE, Bool.not_true, Option.isNone_some]
  simp only [Dh.prime, Dh.ours, Dh.secret] at hf
  split
  · rename_i bad
    simp only [Bool.or_eq_true, decide_eq_true_eq] at bad
    omega
  simp only [Dh.answered, Dh.session, Dh.hash, Dh.host, Dh.ours, Dh.shared, Dh.secret, Dh.prime,
    Dh.signature, ho, hv, hn, hd]

/-- The spec fails the exchange when the negotiated name names no method it runs. -/
theorem receiveDh_no_kex (c : SshSpec.Config) (s : SshSpec.State) (x : SshSpec.Exchange)
    (n : Ssh.Negotiated) (v : Ssh.Ident) (e : Int) (h : Dh.Answers s x n v)
    (hk : SshSpec.kexOf n.kex = none) :
    SshSpec.receiveDh c s e = SshSpec.disconnect s 3 := by
  obtain ⟨hx, hn, hm, hp, hd, ho, hv⟩ := h
  have hpn : x.peer.isNone = false := by
    cases hq : x.peer <;> simp_all
  simp only [SshSpec.receiveDh, hx, hn, hm, hd, ho, hv, hpn, hk, Option.isSome_none,
    Bool.or_false, Bool.false_eq_true, ↓reduceIte, Bool.not_true, Option.isNone_some]

theorem slice_make_val {T : Type} (k : Usize) (l : List T) (h : l.length = k.val) :
    (Array.to_slice (Array.make k l h)).val = l := by
  unfold Array.to_slice; simp

theorem session_or_spec (bi : world.Bytes B) (wi : world.World W B N M)
    (ai : world.Accounts A B) (m : Model B N M A) (c : SshSpec.Config)
    (s : engine.Ssh B W A N M) (laws : Laws bi wi ai m c s.world) (h : B) :
    ∃ sid, engine.Ssh.session_or bi wi ai s h = ok sid ∧
      m.bytes sid = ((view m c s).sessionId).getD (m.bytes h) := by
  unfold engine.Ssh.session_or
  cases hs : s.session_id with
  | none => exact ⟨h, by simp [laws.cloneBytes], by simp [view, hs]⟩
  | some x => exact ⟨x, by simp [laws.cloneBytes], by simp [view, hs]⟩

/-- RFC 4253 section 8, RFC 9142 section 3.2.2, RFC 8268 section 4: the
reply to the peer's `e` from a state with the peer's identification `pi`
and an exchange `x` with algorithms `n`. It fails with KEY_EXCHANGE_FAILED
exactly when the negotiated name names no method the engine runs, or e or
our f is out of range; otherwise its host key, f, signature, session
identifier and keys are the spec's under that method. -/
theorem dh_reply_spec (bi : world.Bytes B) (wi : world.World W B N M)
    (ai : world.Accounts A B) (m : Model B N M A) (c : SshSpec.Config)
    (s : engine.Ssh B W A N M) (laws : Laws bi wi ai m c s.world) (e : N)
    {pi : types.Ident B} {x : engine.Exchange B N M} {n : types.Negotiated B}
    (hp : s.peer_identification = some pi) (hx : s.exchange = some x)
    (hn : x.negotiated = some n)
    (fits : ∀ k, SshSpec.kexOf (negotiated m n).kex = some k →
      Fits (c.codec.identificationBody (ident m pi)) ∧
      Fits (c.codec.identificationBody c.identification) ∧
      Fits (c.codec.kexPayload (kex m x.own)) ∧
      Fits (Dh.host c (view m c s) (negotiated m n)) ∧
      Fits (Dh.signature c (view m c s) (exchange m x) (negotiated m n) k (m.num e))) :
    ∃ r, engine.Ssh.dh_reply bi wi ai s e = ok r ∧
      match r with
      | .Err reason => reason = engine.KEY_EXCHANGE_FAILED ∧
          (SshSpec.kexOf (negotiated m n).kex = none ∨
            ∃ k, SshSpec.kexOf (negotiated m n).kex = some k ∧
              ¬ (Dh.InRange k (m.num e) ∧ Dh.InRange k (Dh.ours c (view m c s) k)))
      | .Ok reply => ∃ k, SshSpec.kexOf (negotiated m n).kex = some k ∧
          Dh.InRange k (m.num e) ∧
          Dh.InRange k (Dh.ours c (view m c s) k) ∧
          m.bytes reply.host_key = Dh.host c (view m c s) (negotiated m n) ∧
          m.num reply.f = Dh.ours c (view m c s) k ∧
          m.bytes reply.signature =
            Dh.signature c (view m c s) (exchange m x) (negotiated m n) k (m.num e) ∧
          m.bytes reply.session_id =
            Dh.session c (view m c s) (exchange m x) (negotiated m n) k (m.num e) ∧
          m.material reply.material = SshSpec.deriveMaterial c.crypto k.hash (negotiated m n)
            (Dh.shared c (view m c s) k (m.num e))
            (Dh.hash c (view m c s) (exchange m x) (negotiated m n) k (m.num e))
            (Dh.session c (view m c s) (exchange m x) (negotiated m n) k (m.num e)) := by
  obtain ⟨sl, hsl, hslv⟩ := laws.asRef n.kex
  obtain ⟨o, ho, hov⟩ := kex_of_spec sl
  have hname : sliceBytes sl = (negotiated m n).kex := by
    simp only [negotiated, sliceBytes, hslv]
  rw [hname] at hov
  cases o with
  | none =>
    refine ⟨.Err engine.KEY_EXCHANGE_FAILED, ?_, rfl, .inl hov.symm⟩
    simp only [engine.Ssh.dh_reply, hp, hx, hn, hsl, bind_ok, ho]
  | some wk =>
  set k := kexMethod wk with hk
  have hkk : SshSpec.kexOf (negotiated m n).kex = some k := by rw [← hov]; rfl
  obtain ⟨fit1, fit2, fit3, fit4, fit5⟩ := fits k hkk
  obtain ⟨g, hg, hgp⟩ := kex_group_spec wk
  obtain ⟨ha, hha, hhav⟩ := kex_hash_spec wk
  have prime : groupPrime g = Dh.prime k := by rw [hgp]; rfl
  have exp : exponent c g s.random_index = Dh.secret c (view m c s) k := by
    simp only [exponent, Dh.secret, prime, view]
  obtain ⟨f, hf, hfv⟩ := laws.dhPublic g s.random_index
  have fval : m.num f = Dh.ours c (view m c s) k := by
    rw [hfv, exp, prime]; rfl
  have base : engine.Ssh.dh_reply bi wi ai s e = (do
      let b ← wi.dh_in_range s.world g e
      if b then
        let b1 ← wi.dh_in_range s.world g f
        if b1 then
          let kk ← wi.dh_shared s.world g s.random_index e
          let host ← wi.host_key s.world s.send_epoch n.host_key
          let t ← wi.ident_body s.world pi
          let i ← wi.identification s.world
          let t1 ← wi.ident_body s.world i
          let t2 ← bi.corecloneCloneInst.clone x.peer_payload
          let t3 ← wi.kex_payload s.world x.own
          let t4 ← bi.corecloneCloneInst.clone host
          let t5 ← wi.clone_num s.world f
          let t6 ← wi.clone_num s.world kk
          let s1 ← lift (Array.to_slice (Array.make 8#usize [
            world.Field.Str t, world.Field.Str t1, world.Field.Str t2, world.Field.Str t3,
            world.Field.Str t4, world.Field.Mpint e, world.Field.Mpint t5, world.Field.Mpint t6]))
          let h ← wi.hash s.world ha s1
          let sid ← engine.Ssh.session_or bi wi ai s h
          let material ← wi.material s.world ha n kk h sid
          let signature ← wi.sign s.world n.host_key host h
          ok (core.result.Result.Ok
            { host_key := host, f, signature, session_id := sid, material })
        else ok (core.result.Result.Err engine.KEY_EXCHANGE_FAILED)
      else ok (core.result.Result.Err engine.KEY_EXCHANGE_FAILED)) := by
    simp only [engine.Ssh.dh_reply, hp, hx, hn, hsl, bind_ok, ho, hg, hf, hha]
  rw [base, laws.dhInRange g e]
  by_cases eg : Dh.InRange k (m.num e)
  · have eb : decide (1 < m.num e ∧ m.num e < (groupPrime g : Int) - 1) = true := by
      rw [prime]; exact decide_eq_true eg
    rw [eb]
    simp only [↓reduceIte, bind_ok, laws.dhInRange g f]
    by_cases fg : Dh.InRange k (Dh.ours c (view m c s) k)
    · have fb : decide (1 < m.num f ∧ m.num f < (groupPrime g : Int) - 1) = true := by
        rw [prime, fval]; exact decide_eq_true fg
      rw [fb]
      obtain ⟨kk, hkk2, hkkv⟩ := laws.dhShared g s.random_index e
      obtain ⟨host, hh, hhv⟩ := laws.hostKey s.send_epoch n.host_key fit4
      obtain ⟨t, ht, htv⟩ := laws.identBody pi fit1
      obtain ⟨i, hi, hiv⟩ := laws.identification
      obtain ⟨t1, ht1, ht1v⟩ := laws.identBody i (by rw [hiv]; exact fit2)
      obtain ⟨t3, ht3, ht3v⟩ := laws.kexPayload x.own fit3
      obtain ⟨h, hh2, hhv2⟩ := laws.hash ha (Array.to_slice (Array.make 8#usize [
        world.Field.Str t, world.Field.Str t1, world.Field.Str x.peer_payload,
        world.Field.Str t3, world.Field.Str host, world.Field.Mpint e, world.Field.Mpint f,
        world.Field.Mpint kk]))
      have kval : m.num kk = Dh.shared c (view m c s) k (m.num e) := by
        rw [hkkv, exp, prime]; rfl
      have hash : m.bytes h =
          Dh.hash c (view m c s) (exchange m x) (negotiated m n) k (m.num e) := by
        rw [hhv2, hhav]
        have hostv : m.bytes host = Dh.host c (view m c s) (negotiated m n) := by
          rw [hhv]; rfl
        simp only [Dh.hash, slice_make_val, List.map_cons, List.map_nil, field,
          htv, ht1v, hiv, ht3v, hostv, fval, kval, SshSpec.exchangeFields, view, hp,
          Option.map_some, Option.getD_some, exchange, hk]
      obtain ⟨sid, hsid, hsidv⟩ := session_or_spec bi wi ai m c s laws h
      obtain ⟨mat, hmat, hmatv⟩ := laws.material ha n kk h sid
      obtain ⟨sg, hsg, hsgv⟩ := laws.sign n.host_key host h (by
        rw [hhv, hash]; exact fit5)
      refine ⟨.Ok ⟨host, f, sg, sid, mat⟩, ?_, k, hkk, eg, fg, by rw [hhv]; rfl, fval, ?_, ?_,
        ?_⟩
      · simp only [↓reduceIte, bind_ok, hkk2, hh, ht, hi, ht1, laws.cloneBytes, ht3,
          laws.cloneNum, lift, hh2, hsid, hmat, hsg]
      · rw [hsgv, hhv, hash]; rfl
      · rw [hsidv, hash]; rfl
      · rw [hmatv, hsidv, hash, hhav, kval]; rfl
    · have fb : decide (1 < m.num f ∧ m.num f < (groupPrime g : Int) - 1) = false := by
        rw [prime, fval]; exact decide_eq_false fg
      rw [fb]
      exact ⟨.Err engine.KEY_EXCHANGE_FAILED, by simp, rfl, .inr ⟨k, hkk, fun h => fg h.2⟩⟩
  · have eb : decide (1 < m.num e ∧ m.num e < (groupPrime g : Int) - 1) = false := by
      rw [prime]; exact decide_eq_false eg
    rw [eb]
    exact ⟨.Err engine.KEY_EXCHANGE_FAILED, by simp, rfl, .inr ⟨k, hkk, fun h => eg h.1⟩⟩

/-- The spec fails the exchange when e or f is out of range. -/
theorem receiveDh_bad (c : SshSpec.Config) (s : SshSpec.State) (x : SshSpec.Exchange)
    (n : Ssh.Negotiated) (v : Ssh.Ident) (k : SshSpec.Kex) (e : Int) (h : Dh.Answers s x n v)
    (hk : SshSpec.kexOf n.kex = some k)
    (bad : ¬ (Dh.InRange k e ∧ Dh.InRange k (Dh.ours c s k))) :
    SshSpec.receiveDh c s e = SshSpec.disconnect s 3 := by
  obtain ⟨hx, hn, hm, hp, hd, ho, hv⟩ := h
  unfold Dh.InRange at bad
  have hpn : x.peer.isNone = false := by
    cases hq : x.peer <;> simp_all
  have p1 := groupPrime_pos k
  simp only [Dh.prime, Dh.ours, Dh.secret] at bad
  simp only [SshSpec.receiveDh, hx, hn, hm, hd, ho, hv, hpn, hk, Option.isSome_none,
    Bool.or_false, Bool.false_eq_true, ↓reduceIte, Bool.not_true, Option.isNone_some]
  split
  · rfl
  · rename_i good
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at good
    split
    · rfl
    · rename_i good'
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at good'
      exact absurd ⟨by omega, by omega⟩ bad

/-- The exchange a state holds, ready to answer: algorithms and the peer's
KEXINIT, no keys, no waiting value, and our KEXINIT sent. -/
structure Ready (x : engine.Exchange B N M) (n : types.Negotiated B) : Prop where
  negotiated : x.negotiated = some n
  material : x.material = none
  peer : x.peer.isSome = true
  pending : x.pending_dh = none
  sent : x.own_sent = true

theorem Ready.answers {m : Model B N M A} {c : SshSpec.Config} {s : engine.Ssh B W A N M}
    {x : engine.Exchange B N M} {n : types.Negotiated B} {pi : types.Ident B}
    (hx : s.exchange = some x) (h : Ready x n) (hp : s.peer_identification = some pi) :
    Dh.Answers (view m c s) (View.exchange m x) (View.negotiated m n) (ident m pi) :=
  ⟨by simp [view, hx], by simp [View.exchange, h.negotiated],
    by simp [View.exchange, h.material], by simp [View.exchange, h.peer],
    by simp [View.exchange, h.pending], by simp [View.exchange, h.sent], by simp [view, hp]⟩

/-- RFC 4253 section 8: the answer once our KEXINIT is sent. -/
theorem answer_dh_spec (bi : world.Bytes B) (wi : world.World W B N M)
    (ai : world.Accounts A B) (m : Model B N M A) (c : SshSpec.Config)
    (s : engine.Ssh B W A N M) (wf : Wf s) (laws : Laws bi wi ai m c s.world) (e : N)
    {x : engine.Exchange B N M} {n : types.Negotiated B} (hx : s.exchange = some x)
    (ready : Ready x n)
    (fitsOutput : (ringList s.output).length + 1 < s.output.slots.val.length)
    (fitsNotices : (ringList s.notices).length < s.notices.slots.val.length)
    (room : ∀ pi, s.peer_identification = some pi →
      (ringList s.transport_ready).length + 2 ≤ s.transport_ready.slots.val.length)
    (fits : Dh.AnswerFits c (view m c s) (m.num e)) :
    ∃ s', engine.Ssh.answer_dh bi wi ai s e = ok s' ∧ Wf s' ∧ Keeps s s' ∧
      view m c s' = SshSpec.receiveDh c (view m c s) (m.num e) := by
  cases hp : s.peer_identification with
  | none =>
    obtain ⟨s', h, w', k, v⟩ := disconnect_spec bi wi ai m c s wf laws fitsOutput fitsNotices
      engine.PROTOCOL_ERROR
    refine ⟨s', by simp [engine.Ssh.answer_dh, engine.Ssh.dh_reply, hp, h], w', k, ?_⟩
    rw [v, protocol_error]
    simp [SshSpec.receiveDh, view, hx, hp, exchange, ready.negotiated, ready.material,
      ready.pending, ready.sent]
  | some pi =>
    have answers := ready.answers (m := m) (c := c) hx hp
    obtain ⟨r, hr, hrv⟩ := dh_reply_spec bi wi ai m c s laws e hp hx ready.negotiated
      (fun kx hkx => (fits _ _ _ answers kx hkx).2)
    cases r with
    | Err reason =>
      obtain ⟨rfl, bad⟩ := hrv
      obtain ⟨s', h, w', k, v⟩ := disconnect_spec bi wi ai m c s wf laws fitsOutput fitsNotices
        engine.KEY_EXCHANGE_FAILED
      refine ⟨s', by simp [engine.Ssh.answer_dh, hr, h], w', k, ?_⟩
      rw [v, key_exchange_failed]
      rcases bad with none | ⟨kx, hkx, bad⟩
      · rw [receiveDh_no_kex c _ _ _ _ _ answers none]
      · rw [receiveDh_bad c _ _ _ _ _ _ answers hkx bad]
    | Ok reply =>
      obtain ⟨kx, hkx, eg, fg, hh, hf, hs, hsid, hmat⟩ := hrv
      obtain ⟨draw, -⟩ := fits _ _ _ answers kx hkx
      have rm := room pi hp
      obtain ⟨i, hi, hiv⟩ := ok_of_spec (U64.add_spec (x := s.random_index) (y := 1#u64)
        (by unfold DrawFits at draw; simp [view] at draw; scalar_tac))
      obtain ⟨r1, h1, w1, l1⟩ := push_spec s.transport_ready _ wf.transportReady
        (types.Msg.KexdhReply reply.host_key reply.f reply.signature) (by omega)
      obtain ⟨r2, h2, w2, l2⟩ := push_spec r1 _ w1 types.Msg.Newkeys
        (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)
      refine ⟨{ s with random_index := i, transport_ready := r2,
                       exchange := some { x with material := some reply.material },
                       session_id := some reply.session_id },
        by simp [engine.Ssh.answer_dh, hr, hi, hx, h1, h2],
        { wf with transportReady := ringWf_of_holds w2,
                  caps := wf.caps.keep rfl rfl rfl (l2.trans l1) rfl rfl rfl rfl },
        ⟨rfl, rfl⟩, ?_⟩
      rw [receiveDh_answers c _ _ _ _ _ _ answers hkx eg fg]
      have one : (1#u64).val = 1 := rfl
      simp only [view, Dh.answered, ringList_of_holds w2, List.map_append, List.map_cons,
        List.map_nil, msg, hh, hf, hs, hsid, hmat, hiv, one, Option.map_some, exchange,
        List.append_assoc, List.cons_append, List.nil_append]

/-- RFC 4253 section 8 (`SshSpec.receiveDh`): the peer's `e` is held until
our KEXINIT is sent, answered once it is, and a protocol error otherwise.
The room and the machine limits are needed only by an answer. -/
theorem receive_dh_spec (bi : world.Bytes B) (wi : world.World W B N M)
    (ai : world.Accounts A B) (m : Model B N M A) (c : SshSpec.Config)
    (s : engine.Ssh B W A N M) (wf : Wf s) (laws : Laws bi wi ai m c s.world) (e : N)
    (fitsOutput : (ringList s.output).length + 1 < s.output.slots.val.length)
    (fitsNotices : (ringList s.notices).length < s.notices.slots.val.length)
    (room : ∀ x n v, Dh.Answers (view m c s) x n v →
      (ringList s.transport_ready).length + 2 ≤ s.transport_ready.slots.val.length)
    (fits : Dh.AnswerFits c (view m c s) (m.num e)) :
    ∃ s', engine.Ssh.receive_dh bi wi ai s e = ok s' ∧ Wf s' ∧ Keeps s s' ∧
      view m c s' = SshSpec.receiveDh c (view m c s) (m.num e) := by
  obtain ⟨s2, h2, w2, k2, v2⟩ := disconnect_spec bi wi ai m c s wf laws fitsOutput fitsNotices
    engine.PROTOCOL_ERROR
  rw [protocol_error] at v2
  have eta : ∀ o, s.exchange = o → { s with exchange := o } = s := by
    intro o ho; cases s; simp_all
  cases hx : s.exchange with
  | none =>
    refine ⟨s2, by simp [engine.Ssh.receive_dh, hx, eta none hx, h2], w2, k2, ?_⟩
    rw [v2]; simp [SshSpec.receiveDh, view, hx]
  | some x =>
    cases hn : x.negotiated with
    | none =>
      have ex : { x with negotiated := none } = x := by cases x; simp_all
      refine ⟨s2, by simp [engine.Ssh.receive_dh, hx, hn, ex, eta _ hx, h2], w2, k2, ?_⟩
      rw [v2]; simp [SshSpec.receiveDh, view, hx, exchange, hn]
    | some n =>
      have ex : { x with negotiated := some n } = x := by cases x; simp_all
      have same : { s with exchange := some { x with negotiated := some n } } = s := by
        rw [ex]; exact eta _ hx
      -- A held value, keys, or no peer KEXINIT: a protocol error on both sides.
      have bad : engine.Ssh.receive_dh bi wi ai s e = engine.Ssh.disconnect bi wi ai
            { s with exchange := some { x with negotiated := some n } } engine.PROTOCOL_ERROR →
          SshSpec.receiveDh c (view m c s) (m.num e) = SshSpec.disconnect (view m c s) 2 →
          ∃ s', engine.Ssh.receive_dh bi wi ai s e = ok s' ∧ Wf s' ∧ Keeps s s' ∧
            view m c s' = SshSpec.receiveDh c (view m c s) (m.num e) := by
        intro hr hs
        exact ⟨s2, by rw [hr, same, h2], w2, k2, by rw [v2, hs]⟩
      cases hm : x.material with
      | some _ =>
        exact bad (by simp [engine.Ssh.receive_dh, hx, hn, hm])
          (by simp [SshSpec.receiveDh, view, hx, exchange, hn, hm])
      | none =>
      cases hq : x.peer with
      | none =>
        exact bad (by simp [engine.Ssh.receive_dh, hx, hn, hm, hq])
          (by simp [SshSpec.receiveDh, view, hx, exchange, hn, hm, hq])
      | some _ =>
      cases hd : x.pending_dh with
      | some _ =>
        exact bad (by simp [engine.Ssh.receive_dh, hx, hn, hm, hq, hd])
          (by simp [SshSpec.receiveDh, view, hx, exchange, hn, hm, hq, hd])
      | none =>
      cases ho : x.own_sent with
      | false =>
        refine ⟨{ s with exchange := some { x with pending_dh := some e } },
          by simp [engine.Ssh.receive_dh, hx, hn, hm, hq, hd, ho],
          { wf with caps := wf.caps.keep rfl rfl rfl rfl rfl rfl rfl rfl }, ⟨rfl, rfl⟩, ?_⟩
        simp [SshSpec.receiveDh, view, hx, exchange, hn, hm, hq, hd, ho]
      | true =>
        have rd : Ready x n := ⟨hn, hm, by simp [hq], hd, ho⟩
        obtain ⟨s', h, w', k, v⟩ := answer_dh_spec bi wi ai m c s wf laws e hx rd fitsOutput
          fitsNotices (fun _ hp => room _ _ _ (rd.answers hx hp)) fits
        have hr : engine.Ssh.receive_dh bi wi ai s e = engine.Ssh.answer_dh bi wi ai
            { s with exchange := some { x with negotiated := some n } } e := by
          simp [engine.Ssh.receive_dh, hx, hn, hm, hq, hd, ho]
        exact ⟨s', by rw [hr, same, h], w', k, v⟩

end SshRefines
