import SshLiveness
import SshMessageWire

/-! # Liveness: the key exchange completes

RFC 4253 §7.3: "Key exchange ends by each side sending an SSH_MSG_NEWKEYS
message." Here a conforming client and a conforming server run over one
connection under the fairness of `SshLiveness` (`Liveness.Exec.Fair`), and
the first key exchange, when it negotiates a Diffie-Hellman group method of
RFC 4253 §8, completes: after a finite time each side has sent NEWKEYS and
processed the other side's NEWKEYS (`dh_kex_completes`). The theorem says
what else can happen, and nothing more: a party closes the connection (RFC
4253 §11.1), or the client does not accept the server's host key or
signature, which RFC 4253 §8 step 3 allows ("C verifies that K_S really is
the host key for S"), or the first exchange negotiates no DH group method
(ECDH, group exchange and methods outside this spec are not covered here).
`Witness.premise_holds` and `Witness.completes_open` show the premise can
hold and the first case is reached with the connection open. `dh_kex_core`
states the refusal in full (`FirstReplyRefused`); `SshTrustedKex` shows it
does not happen when the connection delivers what was sent and the client
trusts the server's host key.

A conforming party is one that meets `PartyLive` and whose connection meets
`ConnOk` (the doc of `PartyLive`: "Together with `ConnOk` on each of its
connections, this is what a conforming party satisfies"). `ConnOk` is
required at moments as late as one likes (`Conforms`), not at every moment:
a weaker premise, and the witness session meets it with the traces of
`SshSatisfiable` and `SshSatisfiableServer`.

The parts:
* how an event of a trace sits among the messages sent and received;
* what the receiver of a message has received before it, from what the
  sender had sent before it (`deliver`);
* how a conforming receiver handles a KEXDH_INIT, a KEXDH_REPLY or a NEWKEYS
  that a conforming sender sent in its first key exchange window
  (`handled`): it processes it, or refuses it for strict KEX and then closes
  the connection, or, the client and a KEXDH_REPLY only, refuses it because
  the key exchange failed;
* the obligations `dhInitObligation`, `dhReplyObligation` and
  `newkeysObligation` of `PartyLive`, carried along an execution. -/

namespace Ssh
namespace Handshake

open Liveness

/-! ## Events among the messages sent and received -/

theorem split_at {t : Trace} {p : Nat} {e : Ev} (h : t[p]? = some e) :
    ∃ A B, t = A ++ e :: B ∧ A.length = p := by
  obtain ⟨hp, he⟩ := List.getElem?_eq_some_iff.mp h
  refine ⟨t.take p, t.drop (p + 1), ?_, by simp; omega⟩
  conv => lhs; rw [← List.take_append_drop p t, List.drop_eq_getElem_cons hp]
  rw [he]

theorem recvMsgs_append (a b : Trace) : recvMsgs (a ++ b) = recvMsgs a ++ recvMsgs b := by
  simp [recvMsgs, List.filterMap_append]

theorem sentMsgs_send (m : Msg) (t : Trace) : sentMsgs (.send m :: t) = m :: sentMsgs t := rfl
theorem sentMsgs_recv (s : Nat) (m : Msg) (h : Handling) (t : Trace) :
    sentMsgs (.recv s m h :: t) = sentMsgs t := rfl
theorem sentMsgs_closed (t : Trace) : sentMsgs (.closed :: t) = sentMsgs t := rfl
theorem recvMsgs_send (m : Msg) (t : Trace) : recvMsgs (.send m :: t) = recvMsgs t := rfl
theorem recvMsgs_recv (s : Nat) (m : Msg) (h : Handling) (t : Trace) :
    recvMsgs (.recv s m h :: t) = m :: recvMsgs t := rfl
theorem recvMsgs_closed (t : Trace) : recvMsgs (.closed :: t) = recvMsgs t := rfl

/-- The message sent at position p is the message at its index among the
messages sent. -/
theorem sent_at {t : Trace} {p : Nat} {m : Msg} (h : t[p]? = some (.send m)) :
    (sentMsgs t)[(sentMsgs (t.take p)).length]? = some m := by
  obtain ⟨A, B, rfl, rfl⟩ := split_at h
  rw [List.take_left' rfl, sentMsgs_append, sentMsgs_send]
  simp

/-- The message received at position p is the message at its index among the
messages received. -/
theorem recv_at {t : Trace} {p s : Nat} {m : Msg} {hh : Handling} (h : t[p]? = some (.recv s m hh)) :
    (recvMsgs t)[(recvMsgs (t.take p)).length]? = some m := by
  obtain ⟨A, B, rfl, rfl⟩ := split_at h
  rw [List.take_left' rfl, recvMsgs_append, recvMsgs_recv]
  simp

/-- The message at index q among those received is received at some
position, with q messages received before it. -/
theorem recv_of_index : ∀ {t : Trace} {q : Nat} {m : Msg}, (recvMsgs t)[q]? = some m →
    ∃ p s hh, t[p]? = some (.recv s m hh) ∧ (recvMsgs (t.take p)).length = q
  | [], _, _, h => by simp [recvMsgs] at h
  | .send m' :: t, q, m, h => by
    rw [recvMsgs_send] at h
    obtain ⟨p, s, hh, h1, h2⟩ := recv_of_index h
    exact ⟨p + 1, s, hh, by simpa using h1, by simpa [recvMsgs_send] using h2⟩
  | .closed :: t, q, m, h => by
    rw [recvMsgs_closed] at h
    obtain ⟨p, s, hh, h1, h2⟩ := recv_of_index h
    exact ⟨p + 1, s, hh, by simpa using h1, by simpa [recvMsgs_closed] using h2⟩
  | .recv s' m' hh' :: t, q, m, h => by
    rw [recvMsgs_recv] at h
    rcases q with _ | q
    · simp at h
      subst h
      exact ⟨0, s', hh', rfl, rfl⟩
    · simp at h
      obtain ⟨p, s, hh, h1, h2⟩ := recv_of_index h
      exact ⟨p + 1, s, hh, by simpa using h1, by simp [recvMsgs_recv, h2]⟩

theorem sentMsgs_take_prefix (t : Trace) (p : Nat) : sentMsgs (t.take p) <+: sentMsgs t :=
  Witness.filterMap_take_prefix _ t p

theorem recvMsgs_take_prefix (t : Trace) (p : Nat) : recvMsgs (t.take p) <+: recvMsgs t :=
  Witness.filterMap_take_prefix _ t p

theorem recvMsgs_prefix {t t' : Trace} (hp : t <+: t') : recvMsgs t <+: recvMsgs t' := by
  obtain ⟨u, rfl⟩ := hp
  rw [recvMsgs_append]
  exact List.prefix_append _ _

theorem eq_take_of_prefix {l l' : List Msg} (h : l <+: l') : l = l'.take l.length :=
  List.prefix_iff_eq_take.mp h

theorem take_prefix_getElem? {t t' : Trace} (hp : t <+: t') {i : Nat} {e : Ev} (h : t[i]? = some e) :
    t'.take i = t.take i := by
  obtain ⟨u, rfl⟩ := hp
  have hi : i ≤ t.length := by
    rcases Nat.lt_or_ge i t.length with hi | hi
    · omega
    · rw [List.getElem?_eq_none hi] at h; cases h
  rw [List.take_append_of_le_length hi]

/-! ## Delivery: what the receiver has received before a message -/

/-- A message one side sent is received by the other after a finite time,
unless the receiver has closed the connection; and what the receiver had
received before it is exactly what the sender had sent before it. -/
theorem deliver {A B : Party} (a : Behaviour A) (b : Behaviour B) (hs : Stream a b) (hd : Delivers a b)
    (n j : Nat) (m : Msg) (hj : (a.tr n)[j]? = some (.send m)) :
    ∃ k, n ≤ k ∧ (¬ NoDisconnect (b.tr k) ∨
      ∃ i s hh, (b.tr k)[i]? = some (.recv s m hh) ∧
        recvMsgs ((b.tr k).take i) = sentMsgs ((a.tr n).take j)) := by
  have h1 := sent_at hj
  generalize hq : (sentMsgs ((a.tr n).take j)).length = q at h1
  have hql : q < (sentMsgs (a.tr n)).length := by
    rcases Nat.lt_or_ge q (sentMsgs (a.tr n)).length with h | h
    · exact h
    · rw [List.getElem?_eq_none h] at h1; cases h1
  obtain ⟨k, hk, hr⟩ := hd n q hql
  refine ⟨k, hk, ?_⟩
  rcases hr with hr | hr
  · right
    have hpa := sentMsgs_prefix (a.prefix_of_le hk)
    have h2 : (recvMsgs (b.tr k))[q]? = some m := by
      obtain ⟨u, hu⟩ := hs k
      rw [← Witness.getElem?_of_prefix hpa h1, ← hu, List.getElem?_append_left hr]
    obtain ⟨p, s, hh, hp1, hp2⟩ := recv_of_index h2
    refine ⟨p, s, hh, hp1, ?_⟩
    rw [eq_take_of_prefix (recvMsgs_take_prefix (b.tr k) p), hp2,
      eq_take_of_prefix (sentMsgs_take_prefix (a.tr n) j), hq]
    obtain ⟨u, hu⟩ := hs k
    obtain ⟨v, hv⟩ := hpa
    calc (recvMsgs (b.tr k)).take q = (recvMsgs (b.tr k) ++ u).take q :=
          (List.take_append_of_le_length (by omega)).symm
      _ = (sentMsgs (a.tr n) ++ v).take q := by rw [hu, hv]
      _ = (sentMsgs (a.tr n)).take q := List.take_append_of_le_length (by omega)
  · exact Or.inl hr

/-! ## Positions of sends and receives -/

theorem recvPositions_snoc (t : Trace) (e : Ev) (p : Msg → Bool) :
    recvPositions (t ++ [e]) p = recvPositions t p ++
      (match e with | .recv _ m _ => if p m then [t.length] else [] | _ => []) := by
  unfold recvPositions
  rw [indexed_snoc, List.filterMap_append]
  congr 1
  cases e with
  | recv s m h => by_cases h' : p m = true <;> simp [h']
  | send => simp
  | closed => simp

theorem recvMsgs_snoc (t : Trace) (e : Ev) :
    recvMsgs (t ++ [e]) = recvMsgs t ++ (match e with | .recv _ m _ => [m] | _ => []) := by
  rw [recvMsgs_append]; cases e <;> rfl

theorem recvPositions_length (t : Trace) (p : Msg → Bool) :
    (recvPositions t p).length = ((recvMsgs t).filter p).length := by
  induction t using List.reverseRecOn with
  | nil => rfl
  | append_singleton t e ih =>
    rw [recvPositions_snoc, recvMsgs_snoc]
    cases e with
    | recv s m h => by_cases h' : p m = true <;> simp [h', ih, List.filter_append]
    | send => simp [ih]
    | closed => simp [ih]

theorem take_snoc_of_le (t : Trace) (e : Ev) {x : Nat} (h : x ≤ t.length) : (t ++ [e]).take x = t.take x :=
  List.take_append_of_le_length h

/-- The k-th position of a send with property p: a send of a message with p,
after k such sends. -/
theorem sendPositions_get (t : Trace) (p : Msg → Bool) (k x : Nat) :
    (sendPositions t p)[k]? = some x ↔
      (∃ m, t[x]? = some (.send m) ∧ p m = true) ∧ ((sentMsgs (t.take x)).filter p).length = k := by
  induction t using List.reverseRecOn generalizing k with
  | nil => simp [sendPositions, indexed, indexedFrom]
  | append_singleton t e ih =>
    rw [sendPositions_snoc]
    rcases Nat.lt_or_ge k (sendPositions t p).length with hk | hk
    · rw [List.getElem?_append_left hk, ih]
      constructor
      · rintro ⟨⟨m, hm, hp⟩, hc⟩
        have hx : x < t.length := (List.getElem?_eq_some_iff.mp hm).1
        refine ⟨⟨m, by rw [List.getElem?_append_left hx]; exact hm, hp⟩, ?_⟩
        rw [take_snoc_of_le t e (by omega)]; exact hc
      · rintro ⟨⟨m, hm, hp⟩, hc⟩
        rcases Nat.lt_or_ge x t.length with hx | hx
        · rw [List.getElem?_append_left hx] at hm
          rw [take_snoc_of_le t e (by omega)] at hc
          exact ⟨⟨m, hm, hp⟩, hc⟩
        · exfalso
          have hx' : x = t.length := by
            have := (List.getElem?_eq_some_iff.mp hm).1; simp at this; omega
          subst hx'
          rw [List.take_left' rfl, ← sendPositions_length] at hc
          omega
    · rw [List.getElem?_append_right hk]
      constructor
      · intro h
        cases e with
        | send m =>
          by_cases hp : p m = true
          · simp only [hp, ↓reduceIte] at h
            have hk' : k - (sendPositions t p).length = 0 := by
              rcases hkk : k - (sendPositions t p).length with _ | j
              · rfl
              · rw [hkk] at h; simp at h
            rw [hk'] at h
            simp at h; subst h
            refine ⟨⟨m, by simp, hp⟩, ?_⟩
            rw [List.take_left' rfl, ← sendPositions_length]; omega
          · simp [hp] at h
        | recv => simp at h
        | closed => simp at h
      · rintro ⟨⟨m, hm, hp⟩, hc⟩
        rcases Nat.lt_or_ge x t.length with hx | hx
        · rw [take_snoc_of_le t e (by omega)] at hc
          rw [List.getElem?_append_left hx] at hm
          exfalso
          have : ((sentMsgs (t.take (x + 1))).filter p).length = k + 1 := by
            rw [List.take_add_one, hm]
            simp [sentMsgs_append, List.filter_append, hc, show sentMsgs [Ev.send m] = [m] from rfl, hp]
          have hle : ((sentMsgs (t.take (x + 1))).filter p).length ≤ ((sentMsgs t).filter p).length :=
            ((sentMsgs_take_prefix t (x + 1)).filter p).length_le
          rw [← sendPositions_length t p] at hle
          omega
        · have hx' : x = t.length := by
            have := (List.getElem?_eq_some_iff.mp hm).1; simp at this; omega
          subst hx'
          simp at hm; subst hm
          rw [List.take_left' rfl, ← sendPositions_length t p] at hc
          have hk0 : k - (sendPositions t p).length = 0 := by omega
          simp only [hp, ↓reduceIte, hk0, List.getElem?_cons_zero]

/-- The k-th position of a receive with property p: a receive of a message
with p, after k such receives. -/
theorem recvPositions_get (t : Trace) (p : Msg → Bool) (k x : Nat) :
    (recvPositions t p)[k]? = some x ↔
      (∃ s m h, t[x]? = some (.recv s m h) ∧ p m = true) ∧ ((recvMsgs (t.take x)).filter p).length = k := by
  induction t using List.reverseRecOn generalizing k with
  | nil => simp [recvPositions, indexed, indexedFrom]
  | append_singleton t e ih =>
    rw [recvPositions_snoc]
    rcases Nat.lt_or_ge k (recvPositions t p).length with hk | hk
    · rw [List.getElem?_append_left hk, ih]
      constructor
      · rintro ⟨⟨s', m, h', hm, hp⟩, hc⟩
        have hx : x < t.length := (List.getElem?_eq_some_iff.mp hm).1
        refine ⟨⟨s', m, h', by rw [List.getElem?_append_left hx]; exact hm, hp⟩, ?_⟩
        rw [take_snoc_of_le t e (by omega)]; exact hc
      · rintro ⟨⟨s', m, h', hm, hp⟩, hc⟩
        rcases Nat.lt_or_ge x t.length with hx | hx
        · rw [List.getElem?_append_left hx] at hm
          rw [take_snoc_of_le t e (by omega)] at hc
          exact ⟨⟨s', m, h', hm, hp⟩, hc⟩
        · exfalso
          have hx' : x = t.length := by
            have := (List.getElem?_eq_some_iff.mp hm).1; simp at this; omega
          subst hx'
          rw [List.take_left' rfl, ← recvPositions_length] at hc
          omega
    · rw [List.getElem?_append_right hk]
      constructor
      · intro h
        cases e with
        | recv s' m h' =>
          by_cases hp : p m = true
          · simp only [hp, ↓reduceIte] at h
            have hk' : k - (recvPositions t p).length = 0 := by
              rcases hkk : k - (recvPositions t p).length with _ | j
              · rfl
              · rw [hkk] at h; simp at h
            rw [hk'] at h
            simp at h; subst h
            refine ⟨⟨s', m, h', by simp, hp⟩, ?_⟩
            rw [List.take_left' rfl, ← recvPositions_length]; omega
          · simp [hp] at h
        | send => simp at h
        | closed => simp at h
      · rintro ⟨⟨s', m, h', hm, hp⟩, hc⟩
        rcases Nat.lt_or_ge x t.length with hx | hx
        · rw [take_snoc_of_le t e (by omega)] at hc
          rw [List.getElem?_append_left hx] at hm
          exfalso
          have : ((recvMsgs (t.take (x + 1))).filter p).length = k + 1 := by
            rw [List.take_add_one, hm]
            simp [recvMsgs_append, List.filter_append, hc, show recvMsgs [Ev.recv s' m h'] = [m] from rfl, hp]
          have hle : ((recvMsgs (t.take (x + 1))).filter p).length ≤ ((recvMsgs t).filter p).length :=
            ((recvMsgs_take_prefix t (x + 1)).filter p).length_le
          rw [← recvPositions_length t p] at hle
          omega
        · have hx' : x = t.length := by
            have := (List.getElem?_eq_some_iff.mp hm).1; simp at this; omega
          subst hx'
          simp at hm; subst hm
          rw [List.take_left' rfl, ← recvPositions_length t p] at hc
          have hk0 : k - (recvPositions t p).length = 0 := by omega
          simp only [hp, ↓reduceIte, hk0, List.getElem?_cons_zero]

/-! ## The next send and the next receive -/

theorem nextSend_snoc (t : Trace) (e : Ev) (j : Nat) :
    nextSend (t ++ [e]) j = (nextSend t j).or
      (match e with | .send m => if j < t.length then some (t.length, m) else none | _ => none) := by
  unfold nextSend
  rw [indexed_snoc, List.findSome?_append]
  cases e <;> simp

theorem nextRecv_snoc (t : Trace) (e : Ev) (j : Nat) :
    nextRecv (t ++ [e]) j = (nextRecv t j).or
      (match e with | .recv _ m h => if j < t.length then some (t.length, m, h) else none | _ => none) := by
  unfold nextRecv
  rw [indexed_snoc, List.findSome?_append]
  cases e <;> simp

theorem getElem?_snoc_lt {t : Trace} {e : Ev} {y : Nat} (h : y < t.length) : (t ++ [e])[y]? = t[y]? :=
  List.getElem?_append_left h

theorem lt_of_getElem?_some {t : Trace} {y : Nat} {e : Ev} (h : t[y]? = some e) : y < t.length :=
  (List.getElem?_eq_some_iff.mp h).1

theorem nextSend_none (t : Trace) (j : Nat) :
    nextSend t j = none ↔ ∀ y m, j < y → t[y]? ≠ some (.send m) := by
  induction t using List.reverseRecOn with
  | nil => simp [nextSend, indexed, indexedFrom]
  | append_singleton t e ih =>
    rw [nextSend_snoc, Option.or_eq_none_iff, ih]
    constructor
    · rintro ⟨h1, h2⟩ y m hy he
      rcases Nat.lt_or_ge y t.length with hl | hl
      · rw [getElem?_snoc_lt hl] at he; exact h1 y m hy he
      · have := lt_of_getElem?_some he
        simp at this
        have hy' : y = t.length := by omega
        subst hy'
        simp at he; subst he
        simp [hy] at h2
    · intro h
      refine ⟨fun y m hy he => h y m hy (by rw [getElem?_snoc_lt (lt_of_getElem?_some he)]; exact he), ?_⟩
      cases e with
      | send m =>
        by_cases hj : j < t.length
        · exact absurd (by simp) (h t.length m hj)
        · simp [hj]
      | recv => rfl
      | closed => rfl

theorem nextRecv_none (t : Trace) (j : Nat) :
    nextRecv t j = none ↔ ∀ y s m h, j < y → t[y]? ≠ some (.recv s m h) := by
  induction t using List.reverseRecOn with
  | nil => simp [nextRecv, indexed, indexedFrom]
  | append_singleton t e ih =>
    rw [nextRecv_snoc, Option.or_eq_none_iff, ih]
    constructor
    · rintro ⟨h1, h2⟩ y s m h hy he
      rcases Nat.lt_or_ge y t.length with hl | hl
      · rw [getElem?_snoc_lt hl] at he; exact h1 y s m h hy he
      · have := lt_of_getElem?_some he
        simp at this
        have hy' : y = t.length := by omega
        subst hy'
        simp at he; subst he
        simp [hy] at h2
    · intro h
      refine ⟨fun y s m h' hy he => h y s m h' hy (by rw [getElem?_snoc_lt (lt_of_getElem?_some he)]; exact he), ?_⟩
      cases e with
      | recv s m h' =>
        by_cases hj : j < t.length
        · exact absurd (by simp) (h t.length s m h' hj)
        · simp [hj]
      | send => rfl
      | closed => rfl

theorem nextSend_iff (t : Trace) (j i : Nat) (m : Msg) :
    nextSend t j = some (i, m) ↔
      j < i ∧ t[i]? = some (.send m) ∧ ∀ y m', j < y → y < i → t[y]? ≠ some (.send m') := by
  induction t using List.reverseRecOn generalizing i m with
  | nil => simp [nextSend, indexed, indexedFrom]
  | append_singleton t e ih =>
    rw [nextSend_snoc]
    cases hn : nextSend t j with
    | some r =>
      obtain ⟨i', m'⟩ := r
      obtain ⟨h1, h2, h3⟩ := (ih i' m').mp hn
      simp only [Option.some_or, Option.some.injEq, Prod.mk.injEq]
      constructor
      · rintro ⟨rfl, rfl⟩
        refine ⟨h1, by rw [getElem?_snoc_lt (lt_of_getElem?_some h2)]; exact h2, fun y m'' hy hyi => ?_⟩
        rw [getElem?_snoc_lt (by have := lt_of_getElem?_some h2; omega)]
        exact h3 y m'' hy hyi
      · rintro ⟨k1, k2, k3⟩
        rcases Nat.lt_or_ge i t.length with hl | hl
        · rw [getElem?_snoc_lt hl] at k2
          have := (ih i m).mpr ⟨k1, k2, fun y m'' hy hyi => by
            have := k3 y m'' hy hyi; rwa [getElem?_snoc_lt (by omega)] at this⟩
          rw [hn] at this
          simp at this
          exact ⟨this.1, this.2⟩
        · have hi' := lt_of_getElem?_some h2
          exact absurd (by rw [getElem?_snoc_lt hi']; exact h2) (k3 i' m' h1 (by omega))
    | none =>
      have hnone := (nextSend_none t j).mp hn
      simp only [Option.none_or]
      constructor
      · intro h
        cases e with
        | send m'' =>
          by_cases hj : j < t.length
          · simp [hj] at h
            obtain ⟨rfl, rfl⟩ := h
            refine ⟨hj, by simp, fun y m' hy hyi => ?_⟩
            rw [getElem?_snoc_lt hyi]
            exact hnone y m' hy
          · simp [hj] at h
        | recv => simp at h
        | closed => simp at h
      · rintro ⟨k1, k2, k3⟩
        rcases Nat.lt_or_ge i t.length with hl | hl
        · rw [getElem?_snoc_lt hl] at k2
          exact absurd k2 (hnone i m k1)
        · have := lt_of_getElem?_some k2
          simp at this
          have hi : i = t.length := by omega
          subst hi
          simp at k2; subst k2
          simp [k1]

theorem nextRecv_iff (t : Trace) (j i : Nat) (m : Msg) (h : Handling) :
    nextRecv t j = some (i, m, h) ↔
      j < i ∧ (∃ s, t[i]? = some (.recv s m h)) ∧ ∀ y s m' h', j < y → y < i → t[y]? ≠ some (.recv s m' h') := by
  induction t using List.reverseRecOn generalizing i m h with
  | nil => simp [nextRecv, indexed, indexedFrom]
  | append_singleton t e ih =>
    rw [nextRecv_snoc]
    cases hn : nextRecv t j with
    | some r =>
      obtain ⟨i', m', h'⟩ := r
      obtain ⟨h1, ⟨s2, h2⟩, h3⟩ := (ih i' m' h').mp hn
      simp only [Option.some_or, Option.some.injEq, Prod.mk.injEq]
      constructor
      · rintro ⟨rfl, rfl, rfl⟩
        refine ⟨h1, ⟨s2, by rw [getElem?_snoc_lt (lt_of_getElem?_some h2)]; exact h2⟩, fun y s m'' h'' hy hyi => ?_⟩
        rw [getElem?_snoc_lt (by have := lt_of_getElem?_some h2; omega)]
        exact h3 y s m'' h'' hy hyi
      · rintro ⟨k1, ⟨s', k2⟩, k3⟩
        rcases Nat.lt_or_ge i t.length with hl | hl
        · rw [getElem?_snoc_lt hl] at k2
          have := (ih i m h).mpr ⟨k1, ⟨s', k2⟩, fun y s m'' h'' hy hyi => by
            have := k3 y s m'' h'' hy hyi; rwa [getElem?_snoc_lt (by omega)] at this⟩
          rw [hn] at this
          simp at this
          exact ⟨this.1, this.2.1, this.2.2⟩
        · have hi' := lt_of_getElem?_some h2
          exact absurd (by rw [getElem?_snoc_lt hi']; exact h2) (k3 i' s2 m' h' h1 (by omega))
    | none =>
      have hnone := (nextRecv_none t j).mp hn
      simp only [Option.none_or]
      constructor
      · intro hh
        cases e with
        | recv s'' m'' h'' =>
          by_cases hj : j < t.length
          · simp [hj] at hh
            obtain ⟨rfl, rfl, rfl⟩ := hh
            refine ⟨hj, ⟨s'', by simp⟩, fun y s m' h' hy hyi => ?_⟩
            rw [getElem?_snoc_lt hyi]
            exact hnone y s m' h' hy
          · simp [hj] at hh
        | send => simp at hh
        | closed => simp at hh
      · rintro ⟨k1, ⟨s', k2⟩, k3⟩
        rcases Nat.lt_or_ge i t.length with hl | hl
        · rw [getElem?_snoc_lt hl] at k2
          exact absurd k2 (hnone i s' m h k1)
        · have := lt_of_getElem?_some k2
          simp at this
          have hi : i = t.length := by omega
          subst hi
          simp at k2; subst k2
          simp [k1]

/-! ## Counting sends and receives -/

theorem sentMsgs_take_succ (t : Trace) (y : Nat) :
    sentMsgs (t.take (y + 1)) = sentMsgs (t.take y) ++
      (match t[y]? with | some (.send m) => [m] | _ => []) := by
  rw [List.take_add_one, sentMsgs_append]
  cases h : t[y]? with
  | none => rfl
  | some e => cases e <;> rfl

theorem recvMsgs_take_succ (t : Trace) (y : Nat) :
    recvMsgs (t.take (y + 1)) = recvMsgs (t.take y) ++
      (match t[y]? with | some (.recv _ m _) => [m] | _ => []) := by
  rw [List.take_add_one, recvMsgs_append]
  cases h : t[y]? with
  | none => rfl
  | some e => cases e <;> rfl

theorem sent_count_mono (t : Trace) {a b : Nat} (h : a ≤ b) :
    (sentMsgs (t.take a)).length ≤ (sentMsgs (t.take b)).length := by
  have : t.take a <+: t.take b := by
    rw [show t.take a = (t.take b).take a by rw [List.take_take, Nat.min_eq_left h]]
    exact List.take_prefix _ _
  exact (sentMsgs_prefix this).length_le

theorem recv_count_mono (t : Trace) {a b : Nat} (h : a ≤ b) :
    (recvMsgs (t.take a)).length ≤ (recvMsgs (t.take b)).length := by
  have : t.take a <+: t.take b := by
    rw [show t.take a = (t.take b).take a by rw [List.take_take, Nat.min_eq_left h]]
    exact List.take_prefix _ _
  exact (recvMsgs_prefix this).length_le

theorem sent_count_at {t : Trace} {y : Nat} {m : Msg} (h : t[y]? = some (.send m)) :
    sentMsgs (t.take (y + 1)) = sentMsgs (t.take y) ++ [m] := by
  rw [sentMsgs_take_succ, h]

theorem recv_count_at {t : Trace} {y s : Nat} {m : Msg} {hh : Handling} (h : t[y]? = some (.recv s m hh)) :
    recvMsgs (t.take (y + 1)) = recvMsgs (t.take y) ++ [m] := by
  rw [recvMsgs_take_succ, h]

/-- No send between a and b: the messages sent before a and before b are the
same. -/
theorem sent_between {t : Trace} {a b : Nat} (hab : a ≤ b)
    (h : ∀ y m, a ≤ y → y < b → t[y]? ≠ some (.send m)) : sentMsgs (t.take b) = sentMsgs (t.take a) := by
  induction b with
  | zero => have : a = 0 := by omega
            rw [this]
  | succ b ih =>
    rcases Nat.lt_or_ge b a with hb | hb
    · have : a = b + 1 := by omega
      rw [this]
    · rw [sentMsgs_take_succ, ih hb (fun y m h1 h2 => h y m h1 (by omega))]
      cases hy : t[b]? with
      | none => simp
      | some e =>
        cases e with
        | send m => exact absurd hy (h b m hb (by omega))
        | recv => simp
        | closed => simp

theorem recv_between {t : Trace} {a b : Nat} (hab : a ≤ b)
    (h : ∀ y s m hh, a ≤ y → y < b → t[y]? ≠ some (.recv s m hh)) :
    recvMsgs (t.take b) = recvMsgs (t.take a) := by
  induction b with
  | zero => have : a = 0 := by omega
            rw [this]
  | succ b ih =>
    rcases Nat.lt_or_ge b a with hb | hb
    · have : a = b + 1 := by omega
      rw [this]
    · rw [recvMsgs_take_succ, ih hb (fun y s m hh h1 h2 => h y s m hh h1 (by omega))]
      cases hy : t[b]? with
      | none => simp
      | some e =>
        cases e with
        | recv s m hh => exact absurd hy (h b s m hh hb (by omega))
        | send => simp
        | closed => simp

/-- The next send after a send is the send at the next index. -/
theorem nextSend_index {t : Trace} {p i : Nat} {m : Msg} (h : nextSend t p = some (i, m)) :
    (sentMsgs (t.take i)).length = (sentMsgs (t.take (p + 1))).length := by
  obtain ⟨h1, -, h3⟩ := (nextSend_iff t p i m).mp h
  rw [sent_between (show p + 1 ≤ i by omega) (fun y m' hy hyi => h3 y m' (by omega) hyi)]

theorem nextRecv_index {t : Trace} {p i : Nat} {m : Msg} {hh : Handling} (h : nextRecv t p = some (i, m, hh)) :
    (recvMsgs (t.take i)).length = (recvMsgs (t.take (p + 1))).length := by
  obtain ⟨h1, -, h3⟩ := (nextRecv_iff t p i m hh).mp h
  rw [recv_between (show p + 1 ≤ i by omega) (fun y s m' h' hy hyi => h3 y s m' h' (by omega) hyi)]

/-- A send at the next index after the send at p is the next send after p. -/
theorem nextSend_of_index {t : Trace} {p i : Nat} {mp m : Msg} (hp : t[p]? = some (.send mp))
    (hi : t[i]? = some (.send m))
    (hc : (sentMsgs (t.take i)).length = (sentMsgs (t.take p)).length + 1) : nextSend t p = some (i, m) := by
  have hpi : p < i := by
    rcases Nat.lt_or_ge p i with h | h
    · exact h
    · have := sent_count_mono t h; omega
  refine (nextSend_iff t p i m).mpr ⟨hpi, hi, fun y m' hy hyi hye => ?_⟩
  have h1 := sent_count_mono t (show y + 1 ≤ i by omega)
  have h2 := sent_count_mono t (show p + 1 ≤ y by omega)
  rw [sent_count_at hye] at h1
  rw [sent_count_at hp] at h2
  simp at h1 h2
  omega

/-! ## Prefixes of positions -/

theorem sendPositions_take_prefix (t : Trace) (n : Nat) (p : Msg → Bool) :
    sendPositions (t.take n) p <+: sendPositions t p := by
  unfold sendPositions indexed
  rw [Witness.indexedFrom_take]
  exact Witness.filterMap_take_prefix _ _ _

theorem recvPositions_take_prefix (t : Trace) (n : Nat) (p : Msg → Bool) :
    recvPositions (t.take n) p <+: recvPositions t p := by
  unfold recvPositions indexed
  rw [Witness.indexedFrom_take]
  exact Witness.filterMap_take_prefix _ _ _

theorem sendPositions_prefix {t t' : Trace} (h : t <+: t') (p : Msg → Bool) :
    sendPositions t p <+: sendPositions t' p := by
  rw [Witness.prefix_take t t' h]; exact sendPositions_take_prefix _ _ _

theorem recvPositions_prefix {t t' : Trace} (h : t <+: t') (p : Msg → Bool) :
    recvPositions t p <+: recvPositions t' p := by
  rw [Witness.prefix_take t t' h]; exact recvPositions_take_prefix _ _ _

/-! ## Message numbers -/

theorem msgNum_kexinit (k : KexInit) : msgNum (.kexinit k) = 20 := by simp [msgNum, encodeMsg]
theorem msgNum_newkeys : msgNum .newkeys = 21 := by simp [msgNum, encodeMsg]
theorem msgNum_kexdhInit (e : Int) : msgNum (.kexdhInit e) = 30 := by simp [msgNum, encodeMsg]
theorem msgNum_kexdhReply (k : Bytes) (f : Int) (g : Bytes) : msgNum (.kexdhReply k f g) = 31 := by
  simp [msgNum, encodeMsg]

/-- A message that decodes as itself and has number 21 is NEWKEYS: the
decoder reads 21 only as NEWKEYS (RFC 4253 §7.3). -/
theorem newkeys_of_msgNum (ctx : Ctx) (m : Msg) (hd : decodeMsg ctx (encodeMsg m) = .ok m)
    (hn : msgNum m = 21) : isNewkeysMsg m = true := by
  cases m with
  | newkeys => rfl
  | unrecognized n b =>
    have hn' : n = 21 := by
      simp [msgNum, encodeMsg] at hn
      exact MessageWireProps.u8 hn
    subst hn'
    exfalso
    simp only [encodeMsg, List.singleton_append] at hd
    rw [WireProps.decodeMsg_cons, MessageWireProps.run'_ok] at hd
    obtain ⟨r, hd⟩ := hd
    rw [show pBody ctx 21 = (do pEnd; pure Msg.newkeys) from rfl] at hd
    rw [MessageWireProps.bind_ok] at hd
    obtain ⟨_, _, _, h2⟩ := hd
    rw [MessageWireProps.pure_ok] at h2
    cases h2.1
  | _ => simp [msgNum, encodeMsg] at hn

/-! ## The sender's window -/

theorem kexWindowOk_append_left (st : Bool) (l r : List Msg) (h : kexWindowOk st (l ++ r) = true) :
    kexWindowOk st l = true := by
  induction l generalizing st with
  | nil => rfl
  | cons m l ih =>
    cases st with
    | false =>
      simp only [List.cons_append, kexWindowOk] at h ⊢
      split at h
      · rw [ite_eq_left_of_eq_true _ _ (eq_true (by assumption))]; exact ih _ h
      · rw [ite_eq_right_of_eq_false _ _ (eq_false (by assumption))]
        simp only [Bool.and_eq_true] at h ⊢
        exact ⟨h.1, ih _ h.2⟩
    | true =>
      simp only [List.cons_append, kexWindowOk] at h ⊢
      split at h
      · rw [ite_eq_left_of_eq_true _ _ (eq_true (by assumption))]; exact ih _ h
      · rw [ite_eq_right_of_eq_false _ _ (eq_false (by assumption))]
        simp only [Bool.and_eq_true] at h ⊢
        exact ⟨h.1, ih _ h.2⟩

/-- RFC 4253 §7.1, "further SSH_MSG_KEXINIT messages MUST NOT be sent": a
sender that keeps the window rule and sends no other message numbered 21
than NEWKEYS sends at most one KEXINIT before its first NEWKEYS. -/
theorem kexinit_count (st : Bool) (l : List Msg) (h : kexWindowOk st l = true)
    (hn : ∀ m ∈ l, isNewkeysMsg m = false) (h21 : ∀ m ∈ l, msgNum m = 21 → isNewkeysMsg m = true) :
    (l.filter isKexinitMsg).length ≤ (if st then 0 else 1) := by
  induction l generalizing st with
  | nil => cases st <;> simp
  | cons m l ih =>
    have hm21 : msgNum m ≠ 21 := fun h' => by
      have := h21 m (by simp) h'; rw [hn m (by simp)] at this; cases this
    have ihn := fun st h => ih st h (fun x hx => hn x (by simp [hx])) (fun x hx => h21 x (by simp [hx]))
    cases st with
    | false =>
      show _ ≤ 1
      simp only [kexWindowOk] at h
      by_cases h20 : msgNum m = 20
      · rw [ite_eq_left_of_eq_true _ _ (eq_true h20)] at h
        have h0 : (l.filter isKexinitMsg).length ≤ 0 := ihn true h
        rw [List.filter_cons]
        have h00 : (l.filter isKexinitMsg).length = 0 := by omega
        split <;> simp [h00]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false h20)] at h
        simp only [Bool.and_eq_true] at h
        have h0 : (l.filter isKexinitMsg).length ≤ 1 := ihn false h.2
        have hk : isKexinitMsg m = false := by
          cases m <;> simp_all [isKexinitMsg, msgNum_kexinit]
        rw [List.filter_cons, hk]
        simpa using h0
    | true =>
      show _ ≤ 0
      simp only [kexWindowOk] at h
      rw [ite_eq_right_of_eq_false _ _ (eq_false hm21)] at h
      simp only [Bool.and_eq_true] at h
      have h0 : (l.filter isKexinitMsg).length ≤ 0 := ihn true h.2
      have hk : isKexinitMsg m = false := by
        cases m with
        | kexinit k => simp [msgNum_kexinit, kexAllowed, isTransportGeneric, isAlgNegotiation,
            isKexMethodSpecific] at h
        | _ => rfl
      rw [List.filter_cons, hk]
      simpa using h0

/-! ## Counting with a property -/

theorem sent_count_mono_p (t : Trace) (p : Msg → Bool) {a b : Nat} (h : a ≤ b) :
    ((sentMsgs (t.take a)).filter p).length ≤ ((sentMsgs (t.take b)).filter p).length := by
  have : t.take a <+: t.take b := by
    rw [show t.take a = (t.take b).take a by rw [List.take_take, Nat.min_eq_left h]]
    exact List.take_prefix _ _
  exact ((sentMsgs_prefix this).filter p).length_le

theorem recv_count_mono_p (t : Trace) (p : Msg → Bool) {a b : Nat} (h : a ≤ b) :
    ((recvMsgs (t.take a)).filter p).length ≤ ((recvMsgs (t.take b)).filter p).length := by
  have : t.take a <+: t.take b := by
    rw [show t.take a = (t.take b).take a by rw [List.take_take, Nat.min_eq_left h]]
    exact List.take_prefix _ _
  exact ((recvMsgs_prefix this).filter p).length_le

theorem filter_length_eq_zero {l : List Msg} {p : Msg → Bool} (h : (l.filter p).length = 0) :
    ∀ m ∈ l, p m = false := by
  intro m hm
  have : l.filter p = [] := List.length_eq_zero_iff.mp h
  by_contra hc
  have : m ∈ l.filter p := List.mem_filter.mpr ⟨hm, by simpa using hc⟩
  simp_all

/-! ## The receiver's view of the peer's window -/

/-- RFC 4253 §7.1-§7.3 in receive order: with no NEWKEYS received, the peer
is inside its window exactly when a KEXINIT was received. -/
theorem recvKexState_noNewkeys (st : Bool) (t : Trace) (h : ∀ m ∈ recvMsgs t, isNewkeysMsg m = false) :
    recvKexState st t = (st || (recvMsgs t).any isKexinitMsg) := by
  induction t generalizing st with
  | nil => simp [recvKexState, recvMsgs]
  | cons e t ih =>
    cases e with
    | send m => simp only [recvKexState, recvMsgs_send]; exact ih st (by rw [recvMsgs_send] at h; exact h)
    | closed => simp only [recvKexState, recvMsgs_closed]; exact ih st (by rw [recvMsgs_closed] at h; exact h)
    | recv s m hh =>
      rw [recvMsgs_recv] at h ⊢
      have hm : isNewkeysMsg m = false := h m (by simp)
      have ht := fun x hx => h x (List.mem_cons_of_mem _ hx)
      simp only [recvKexState]
      rw [ih _ ht]
      cases m <;> simp_all [isKexinitMsg, isNewkeysMsg]

/-- What a receiver knows at position i when what it had received before i
is a list with one KEXINIT and no NEWKEYS. -/
theorem recv_view (tR : Trace) (i : Nat) (hn : ((recvMsgs (tR.take i)).filter isNewkeysMsg).length = 0)
    (hk : ((recvMsgs (tR.take i)).filter isKexinitMsg).length = 1) :
    peerInKexWindow tR i = true ∧ (recvPositions (tR.take i) isNewkeysMsg).length = 0 := by
  refine ⟨?_, by rw [recvPositions_length]; exact hn⟩
  unfold peerInKexWindow
  rw [recvKexState_noNewkeys _ _ (filter_length_eq_zero hn)]
  simp only [Bool.false_or, List.any_eq_true]
  obtain ⟨m, hm⟩ : ∃ m, m ∈ (recvMsgs (tR.take i)).filter isKexinitMsg := by
    cases hl : (recvMsgs (tR.take i)).filter isKexinitMsg with
    | nil => rw [hl] at hk; simp at hk
    | cons x _ => exact ⟨x, by simp⟩
  exact ⟨m, (List.mem_filter.mp hm).1, (List.mem_filter.mp hm).2⟩

/-- The sender's first window: before a position j inside it (or at its
end), the sender has sent no NEWKEYS and exactly one KEXINIT. -/
theorem sender_window (t : Trace) (hk : KexWindowOk (sentMsgs t))
    (h21 : ∀ (y : Nat) (m : Msg), t[y]? = some (Ev.send m) → msgNum m = 21 → isNewkeysMsg m = true)
    (a e : Nat) (hw : ownWindow t 0 = some (a, e)) (j : Nat) (haj : a < j) (hje : j ≤ e) :
    ((sentMsgs (t.take j)).filter isNewkeysMsg).length = 0 ∧
      ((sentMsgs (t.take j)).filter isKexinitMsg).length = 1 := by
  unfold ownWindow at hw
  cases ha : (sendPositions t isKexinitMsg)[0]? with
  | none => rw [ha] at hw; cases hw
  | some a' =>
    rw [ha] at hw
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hw
    obtain ⟨rfl, he⟩ := hw
    obtain ⟨⟨ka, hka, hkk⟩, hc0⟩ := (sendPositions_get t isKexinitMsg 0 a').mp ha
    have hnk : ((sentMsgs (t.take j)).filter isNewkeysMsg).length = 0 := by
      cases hn : (sendPositions t isNewkeysMsg)[0]? with
      | none =>
        have : (sendPositions t isNewkeysMsg).length = 0 := by
          rcases Nat.eq_zero_or_pos (sendPositions t isNewkeysMsg).length with h0 | h0
          · exact h0
          · rw [List.getElem?_eq_getElem h0] at hn; cases hn
        rw [sendPositions_length] at this
        have := (sentMsgs_take_prefix t j).filter isNewkeysMsg |>.length_le
        omega
      | some x =>
        rw [hn] at he
        simp at he
        subst he
        obtain ⟨-, hc⟩ := (sendPositions_get t isNewkeysMsg 0 x).mp hn
        have := sent_count_mono_p t isNewkeysMsg hje
        omega
    refine ⟨hnk, le_antisymm ?_ ?_⟩
    · have hwin := kexWindowOk_append_left false (sentMsgs (t.take j)) (sentMsgs (t.drop j)) (by
        rw [← sentMsgs_append, List.take_append_drop]; exact hk)
      have := kexinit_count false _ hwin (filter_length_eq_zero hnk) (fun m hm h' => by
        obtain ⟨y, hy, hye⟩ : ∃ y, y < j ∧ t[y]? = some (.send m) := by
          have hm' := mem_sentMsgs.mp hm
          obtain ⟨y, hy⟩ := List.mem_iff_getElem?.mp hm'
          have hyl := lt_of_getElem?_some hy
          rw [List.getElem?_take] at hy
          simp at hyl
          refine ⟨y, hyl.1, ?_⟩
          rw [WireProps.ite_pos' hyl.1] at hy
          exact hy
        exact h21 y m hye h')
      simpa using this
    · have h1 := sent_count_mono_p t isKexinitMsg (show a' + 1 ≤ j by omega)
      rw [sent_count_at hka] at h1
      simp [List.filter_append, hc0, hkk] at h1
      omega

/-- The first KEXINIT in a list has one index. -/
theorem first_kexinit_unique {L A B : List Msg} {x y : Msg} (hA : A ++ [x] <+: L) (hB : B ++ [y] <+: L)
    (hx : isKexinitMsg x = true) (hy : isKexinitMsg y = true)
    (hA0 : ∀ m ∈ A, isKexinitMsg m = false) (hB0 : ∀ m ∈ B, isKexinitMsg m = false) :
    A.length = B.length := by
  have gA : L[A.length]? = some x := Witness.getElem?_of_prefix hA (by simp)
  have gB : L[B.length]? = some y := Witness.getElem?_of_prefix hB (by simp)
  rcases Nat.lt_trichotomy A.length B.length with h | h | h
  · exfalso
    have : (B ++ [y])[A.length]? = some x := by
      obtain ⟨u, hu⟩ := hB
      rw [← hu, List.getElem?_append_left (by simp; omega)] at gA
      exact gA
    rw [List.getElem?_append_left h] at this
    have := hB0 x (List.mem_of_getElem? this)
    rw [hx] at this; cases this
  · exact h
  · exfalso
    have : (A ++ [x])[B.length]? = some y := by
      obtain ⟨u, hu⟩ := hA
      rw [← hu, List.getElem?_append_left (by simp; omega)] at gB
      exact gB
    rw [List.getElem?_append_left h] at this
    have := hA0 y (List.mem_of_getElem? this)
    rw [hy] at this; cases this

/-! ## The packet after the peer's KEXINIT -/

/-- When the receiver at position i had received exactly what the sender had
sent before position j, with one KEXINIT among it, and i is the next packet
after the receiver's k-th received KEXINIT, then k = 0 and j is the sender's
next send after its first KEXINIT. -/
theorem guess_index (tS tR : Trace) (a j i s : Nat) (mj : Msg) (hh : Handling)
    (ha : (sendPositions tS isKexinitMsg)[0]? = some a) (hj : tS[j]? = some (.send mj)) (haj : a < j)
    (hview : recvMsgs (tR.take i) = sentMsgs (tS.take j)) (hi : tR[i]? = some (.recv s mj hh))
    (hk1 : ((sentMsgs (tS.take j)).filter isKexinitMsg).length = 1)
    (k : Nat) (w : Nat × Nat) (hw : peerWindow tR k = some w)
    (hn : (nextRecv tR w.1).map (·.1) = some i) :
    k = 0 ∧ nextSend tS a = some (j, mj) := by
  unfold peerWindow at hw
  cases hx : (recvPositions tR isKexinitMsg)[k]? with
  | none => rw [hx] at hw; cases hw
  | some x =>
    rw [hx] at hw
    simp only [Option.map_some, Option.some.injEq] at hw
    subst hw
    simp only at hn
    obtain ⟨⟨sx, mx, hx', hmx, hkx⟩, hcx⟩ := (recvPositions_get tR isKexinitMsg k x).mp hx
    cases hnr : nextRecv tR x with
    | none => rw [hnr] at hn; cases hn
    | some r =>
      obtain ⟨i', m', h'⟩ := r
      rw [hnr] at hn
      simp at hn
      subst hn
      have hidx := nextRecv_index hnr
      obtain ⟨hxi, -, -⟩ := (nextRecv_iff tR x i' m' h').mp hnr
      -- the KEXINIT at x is among what was received before i'
      have hcount := recv_count_mono_p tR isKexinitMsg (show x + 1 ≤ i' by omega)
      rw [recv_count_at hmx, hview] at hcount
      simp [List.filter_append, hkx, hcx, hk1] at hcount
      have hk0 : k = 0 := by omega
      subst hk0
      refine ⟨rfl, ?_⟩
      obtain ⟨⟨ka, hka, hkk⟩, hca⟩ := (sendPositions_get tS isKexinitMsg 0 a).mp ha
      -- both first KEXINITs sit at one index of the list sent before j
      have hpre1 : recvMsgs (tR.take x) ++ [mx] <+: sentMsgs (tS.take j) := by
        rw [← recv_count_at hmx, ← hview]
        rw [show tR.take (x + 1) = (tR.take i').take (x + 1) by
          rw [List.take_take, Nat.min_eq_left (by omega)]]
        exact recvMsgs_take_prefix _ _
      have hpre2 : sentMsgs (tS.take a) ++ [ka] <+: sentMsgs (tS.take j) := by
        rw [← sent_count_at hka]
        rw [show tS.take (a + 1) = (tS.take j).take (a + 1) by
          rw [List.take_take, Nat.min_eq_left (by omega)]]
        exact sentMsgs_take_prefix _ _
      have heq := first_kexinit_unique hpre1 hpre2 hkx hkk (filter_length_eq_zero hcx)
        (filter_length_eq_zero hca)
      apply nextSend_of_index hka hj
      rw [← hview, hidx, recv_count_at hmx]
      simp
      omega

/-- The packet at position i is not the packet after a wrong guess
(`wrongGuessAt`), when it is not the sender's next send after its first
KEXINIT or the guess was right. -/
theorem wrongGuess_false (side : Side) (tS tR : Trace) (a j i s : Nat) (mj : Msg) (hh : Handling)
    (ha : (sendPositions tS isKexinitMsg)[0]? = some a) (hj : tS[j]? = some (.send mj)) (haj : a < j)
    (hview : recvMsgs (tR.take i) = sentMsgs (tS.take j)) (hi : tR[i]? = some (.recv s mj hh))
    (hk1 : ((sentMsgs (tS.take j)).filter isKexinitMsg).length = 1)
    (hg : ∀ sq kp c s', peerKexinit tR 0 = some (sq, kp) → kexPairMsgs side tR 0 = some (c, s') →
      kp.firstKexFollows = true → guessWrong rfcCaps c s' = true → nextSend tS a ≠ some (j, mj)) :
    wrongGuessAt side tR i = false := by
  unfold wrongGuessAt
  rw [List.any_eq_false]
  intro k _
  split
  · rename_i w sq kp c s' hw hp hc
    cases hf : kp.firstKexFollows
    · simp
    cases hgw : guessWrong rfcCaps c s'
    · simp
    cases hn : (nextRecv tR w.1).map (·.1) == some i
    · simp
    exfalso
    have hn' : (nextRecv tR w.1).map (·.1) = some i := by simpa using hn
    obtain ⟨rfl, hns⟩ := guess_index tS tR a j i s mj hh ha hj haj hview hi hk1 k w hw hn'
    exact hg sq kp c s' hp hc hf hgw hns
  · simp

/-! ## How a conforming receiver handles the key exchange messages -/

/-- A conforming receiver handles a KEXDH_INIT, a KEXDH_REPLY or a NEWKEYS
that the peer may send there (its role allows it, the peer is in its key
exchange window), that is not the packet after a wrong guess, that keeps
the sender's content rules and whose DH value is in range: it processes it,
or refuses it for strict KEX (strict KEX §3.2), or, the client only, refuses
it because the key exchange failed (RFC 4253 §8 step 3). -/
theorem handled (P : Prims) (c : Conn) (hH : HandlingOk P c) (i s : Nat) (m : Msg) (hh : Handling)
    (hev : c.trace[i]? = some (.recv s m hh))
    (hm : (∃ e, m = .kexdhInit e) ∨ (∃ k f g, m = .kexdhReply k f g) ∨ m = .newkeys)
    (hsend : senderOf m = none ∨ senderOf m = some (otherSide c.side))
    (hwin : peerInKexWindow c.trace i = true) (hng : wrongGuessAt c.side c.trace i = false)
    (hsv : m.SendValid) (hdv : ¬ DhValueBad c.side c.trace i m) :
    hh = .processed ∨ hh = .refused .strictKex ∨
      (c.side = .client ∧ hh = .refused .kexFailed ∧ ∃ k f g, m = .kexdhReply k f g) := by
  obtain ⟨-, hcase⟩ := hH i s m hh hev
  have hnum : msgNum m = 30 ∨ msgNum m = 31 ∨ msgNum m = 21 := by
    rcases hm with ⟨e, rfl⟩ | ⟨k, f, g, rfl⟩ | rfl
    · exact Or.inl (msgNum_kexdhInit e)
    · exact Or.inr (Or.inl (msgNum_kexdhReply k f g))
    · exact Or.inr (Or.inr msgNum_newkeys)
  have hunrec : isUnrec m = false := by rcases hm with ⟨e, rfl⟩ | ⟨k, f, g, rfl⟩ | rfl <;> rfl
  cases hh with
  | processed => exact Or.inl rfl
  | ignored =>
    exfalso
    rcases hcase with ⟨d, rfl⟩ | ⟨a, ms, l, rfl⟩ | hu | hw | ⟨ci, r, w, q, -, -, -, rfl, -⟩ |
        ⟨-, ⟨u, sv, a, rfl⟩, -⟩ | ⟨hd, -⟩
    · simp at hm
    · simp at hm
    · rw [hunrec] at hu; cases hu
    · rw [hng] at hw; cases hw
    · simp at hm
    · simp at hm
    · rcases hm with ⟨e, rfl⟩ | ⟨k, f, g, rfl⟩ | rfl <;> cases hd
  | refused r =>
    cases r with
    | strictKex => exact Or.inr (Or.inl rfl)
    | kexFailed =>
      obtain ⟨hc, hr⟩ := hcase
      refine Or.inr (Or.inr ⟨hc, rfl, ?_⟩)
      rcases hr with ⟨k, f, g, rfl, -⟩ | ⟨k, q, g, rfl, -⟩ | ⟨k, f, g, rfl, -⟩
      · exact ⟨k, f, g, rfl⟩
      · rcases hm with ⟨e, h⟩ | ⟨k', f', g', h⟩ | h <;> cases h
      · rcases hm with ⟨e, h⟩ | ⟨k', f', g', h⟩ | h <;> cases h
    | kexWindow =>
      exfalso
      obtain ⟨-, hk, -⟩ := hcase
      rcases hnum with h | h | h <;> rw [h] at hk <;> cases hk
    | beforeAuth =>
      exfalso
      obtain ⟨-, hk, -⟩ := hcase
      omega
    | content =>
      exfalso
      rcases hcase with ⟨hn, -⟩ | ⟨-, n, body, e, rfl, -⟩
      · exact hn hsv
      · cases hunrec
    | dhValue =>
      exfalso
      rcases hcase with hd | hd | hd
      · exact hdv hd
      · rcases hm with ⟨e, rfl⟩ | ⟨k, f, g, rfl⟩ | rfl <;> simp [EcdhValueBad] at hd
      · rcases hm with ⟨e, rfl⟩ | ⟨k, f, g, rfl⟩ | rfl <;> simp [GexValueBad] at hd
    | outOfState =>
      exfalso
      obtain ⟨hpc, -⟩ := hcase
      apply hpc
      refine ⟨hsend, ?_⟩
      rcases hm with ⟨e, rfl⟩ | ⟨k, f, g, rfl⟩ | rfl <;> exact hwin

/-! ## Membership in the trace accessors -/

theorem mem_indexedFrom_iff {α : Type} (k : Nat) (l : List α) (i : Nat) (x : α) :
    (i, x) ∈ indexedFrom k l ↔ k ≤ i ∧ l[i - k]? = some x := by
  induction l generalizing k with
  | nil => simp [indexedFrom]
  | cons y l ih =>
    simp only [indexedFrom, List.mem_cons, Prod.mk.injEq, ih]
    constructor
    · rintro (⟨rfl, rfl⟩ | ⟨h1, h2⟩)
      · simp
      · refine ⟨by omega, ?_⟩
        rw [show i - k = (i - (k + 1)) + 1 by omega, List.getElem?_cons_succ]
        exact h2
    · rintro ⟨h1, h2⟩
      rcases Nat.eq_or_lt_of_le h1 with rfl | h1
      · left; simp at h2; exact ⟨rfl, h2.symm⟩
      · right
        refine ⟨by omega, ?_⟩
        rw [show i - k = (i - (k + 1)) + 1 by omega, List.getElem?_cons_succ] at h2
        exact h2

theorem mem_indexed_iff {α : Type} (l : List α) (i : Nat) (x : α) : (i, x) ∈ indexed l ↔ l[i]? = some x := by
  unfold indexed; rw [mem_indexedFrom_iff]; simp

theorem mem_processedInitsIn (t : Trace) (w : Nat × Nat) (i : Nat) (e : Int) :
    (i, e) ∈ processedInitsIn t w ↔
      (∃ s, t[i]? = some (.recv s (.kexdhInit e) .processed)) ∧ w.1 < i ∧ i < w.2 := by
  unfold processedInitsIn
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨⟨i', ev⟩, hm, hf⟩
    rw [mem_indexed_iff] at hm
    rcases ev with _ | ⟨s0, m0, h0⟩ | _ <;> try (simp at hf; done)
    rcases h0 with _ | _ | _ <;> try (simp at hf; done)
    cases m0 <;> try (simp at hf; done)
    simp only [Option.ite_none_right_eq_some, Option.some.injEq, Prod.mk.injEq] at hf
    obtain ⟨⟨h1, h2⟩, rfl, rfl⟩ := hf
    exact ⟨⟨s0, hm⟩, h1, h2⟩
  · rintro ⟨⟨s, hs⟩, h1, h2⟩
    exact ⟨(i, .recv s (.kexdhInit e) .processed), (mem_indexed_iff _ _ _).mpr hs, by simp [h1, h2]⟩

theorem mem_processedRepliesIn (t : Trace) (w : Nat × Nat) (i : Nat) (k : Bytes) (f : Int) (g : Bytes) :
    (i, k, f, g) ∈ processedRepliesIn t w ↔
      (∃ s, t[i]? = some (.recv s (.kexdhReply k f g) .processed)) ∧ w.1 < i ∧ i < w.2 := by
  unfold processedRepliesIn
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨⟨i', ev⟩, hm, hf⟩
    rw [mem_indexed_iff] at hm
    rcases ev with _ | ⟨s0, m0, h0⟩ | _ <;> try (simp at hf; done)
    rcases h0 with _ | _ | _ <;> try (simp at hf; done)
    cases m0 <;> try (simp at hf; done)
    simp only [Option.ite_none_right_eq_some, Option.some.injEq, Prod.mk.injEq] at hf
    obtain ⟨⟨h1, h2⟩, rfl, rfl, rfl, rfl⟩ := hf
    exact ⟨⟨s0, hm⟩, h1, h2⟩
  · rintro ⟨⟨s, hs⟩, h1, h2⟩
    exact ⟨(i, .recv s (.kexdhReply k f g) .processed), (mem_indexed_iff _ _ _).mpr hs, by simp [h1, h2]⟩

theorem mem_sentIn (t : Trace) (w : Nat × Nat) (j : Nat) (m : Msg) :
    (j, m) ∈ sentIn t w ↔ t[j]? = some (.send m) ∧ w.1 < j ∧ j < w.2 := by
  unfold sentIn
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨⟨i', ev⟩, hm, hf⟩
    rw [mem_indexed_iff] at hm
    cases ev with
    | send m' =>
      simp only at hf
      split at hf
      · simp at hf; obtain ⟨rfl, rfl⟩ := hf
        exact ⟨hm, by assumption⟩
      · cases hf
    | recv => simp at hf
    | closed => simp at hf
  · rintro ⟨hs, h1, h2⟩
    exact ⟨(j, .send m), (mem_indexed_iff _ _ _).mpr hs, by simp [h1, h2]⟩

theorem mem_methodSentIn (side : Side) (t : Trace) (k j : Nat) (m : Msg) :
    (j, m) ∈ methodSentIn side t k ↔ ∃ w, ownWindow t k = some w ∧ (j, m) ∈ sentIn t w ∧
      (ownGuessWrong side t k = true → (nextSend t w.1).map (·.1) ≠ some j) := by
  unfold methodSentIn
  cases hw : ownWindow t k with
  | none => simp
  | some w =>
    simp only [Option.some.injEq, exists_eq_left']
    cases hg : ownGuessWrong side t k
    · simp
    · simp only [↓reduceIte, List.mem_filter, forall_const]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨h1, fun h => ?_⟩
        rw [h] at h2; simp at h2
      · rintro ⟨h1, h2⟩
        refine ⟨h1, ?_⟩
        cases hn : (nextSend t w.1).map (·.1) with
        | none => rfl
        | some x =>
          have : x ≠ j := fun h => h2 (by rw [hn, h])
          simp [Ne.symm this]

theorem mem_effectiveInits (side : Side) (t : Trace) (k j : Nat) (e : Int) :
    (j, e) ∈ effectiveInits side t k ↔ (j, .kexdhInit e) ∈ methodSentIn side t k := by
  unfold effectiveInits kexdhInitsOf
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨⟨j', m'⟩, hm, hf⟩
    cases m' <;> simp at hf
    obtain ⟨rfl, rfl⟩ := hf
    exact hm
  · intro h
    exact ⟨_, h, rfl⟩

theorem mem_sentRepliesIn (side : Side) (t : Trace) (k' j : Nat) (k : Bytes) (f : Int) (g : Bytes) :
    (j, k, f, g) ∈ sentRepliesIn side t k' ↔ (j, .kexdhReply k f g) ∈ methodSentIn side t k' := by
  unfold sentRepliesIn
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨⟨j', m'⟩, hm, hf⟩
    cases m' <;> simp at hf
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hf
    exact hm
  · intro h
    exact ⟨_, h, rfl⟩

/-! ## What stays as a trace grows -/

theorem ownKexinit_prefix {t t' : Trace} (hp : t <+: t') {k : Nat} {x : KexInit}
    (h : ownKexinit t k = some x) : ownKexinit t' k = some x :=
  Witness.getElem?_of_prefix ((sentMsgs_prefix hp).filterMap kexinitOf) h

theorem recvSeqMsgs_prefix {t t' : Trace} (hp : t <+: t') : recvSeqMsgs t <+: recvSeqMsgs t' := by
  obtain ⟨u, rfl⟩ := hp
  simp only [recvSeqMsgs, List.filterMap_append]
  exact List.prefix_append _ _

theorem peerKexinit_prefix {t t' : Trace} (hp : t <+: t') {k : Nat} {x : Nat × KexInit}
    (h : peerKexinit t k = some x) : peerKexinit t' k = some x :=
  Witness.getElem?_of_prefix ((recvSeqMsgs_prefix hp).filterMap _) h

theorem kexPairMsgs_prefix {t t' : Trace} (hp : t <+: t') (side : Side) {k : Nat} {x : KexInit × KexInit}
    (h : kexPairMsgs side t k = some x) : kexPairMsgs side t' k = some x := by
  unfold kexPairMsgs at h ⊢
  cases ho : ownKexinit t k with
  | none => rw [ho] at h; cases h
  | some o =>
    cases hq : peerKexinit t k with
    | none => rw [ho, hq] at h; cases h
    | some q =>
      rw [ownKexinit_prefix hp ho, peerKexinit_prefix hp hq]
      rw [ho, hq] at h
      exact h

theorem ownGuessWrong_prefix {t t' : Trace} (hp : t <+: t') (side : Side) {k : Nat}
    (h : (kexPairMsgs side t k).isSome = true) : ownGuessWrong side t' k = ownGuessWrong side t k := by
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp h
  have ho : (ownKexinit t k).isSome = true := by
    unfold kexPairMsgs at hx
    cases ho : ownKexinit t k with
    | none => rw [ho] at hx; cases hx
    | some _ => rfl
  obtain ⟨o, ho⟩ := Option.isSome_iff_exists.mp ho
  unfold ownGuessWrong
  rw [ownKexinit_prefix hp ho, kexPairMsgs_prefix hp side hx, ho, hx]

theorem sendPositions_get_prefix {t t' : Trace} (hp : t <+: t') (p : Msg → Bool) {k x : Nat}
    (h : (sendPositions t p)[k]? = some x) : (sendPositions t' p)[k]? = some x :=
  Witness.getElem?_of_prefix (sendPositions_prefix hp p) h

theorem recvPositions_get_prefix {t t' : Trace} (hp : t <+: t') (p : Msg → Bool) {k x : Nat}
    (h : (recvPositions t p)[k]? = some x) : (recvPositions t' p)[k]? = some x :=
  Witness.getElem?_of_prefix (recvPositions_prefix hp p) h

/-- A position that is not the k-th send with p in a trace, and lies past
its end, is not the k-th in an extension either: the k-th of the extension
lies at or past the end of the trace. -/
theorem sendPositions_none_prefix {t t' : Trace} (hp : t <+: t') (p : Msg → Bool) {k x : Nat}
    (h : (sendPositions t p)[k]? = none) (h' : (sendPositions t' p)[k]? = some x) : t.length ≤ x := by
  rcases Nat.lt_or_ge x t.length with hx | hx
  · exfalso
    obtain ⟨⟨m, hm, hpm⟩, hc⟩ := (sendPositions_get t' p k x).mp h'
    have hm' : t[x]? = some (.send m) := by
      obtain ⟨u, rfl⟩ := hp; rwa [List.getElem?_append_left hx] at hm
    have hc' : ((sentMsgs (t.take x)).filter p).length = k := by
      obtain ⟨u, rfl⟩ := hp; rwa [List.take_append_of_le_length (by omega)] at hc
    have := (sendPositions_get t p k x).mpr ⟨⟨m, hm', hpm⟩, hc'⟩
    rw [h] at this; cases this
  · exact hx

theorem recvPositions_none_prefix {t t' : Trace} (hp : t <+: t') (p : Msg → Bool) {k x : Nat}
    (h : (recvPositions t p)[k]? = none) (h' : (recvPositions t' p)[k]? = some x) : t.length ≤ x := by
  rcases Nat.lt_or_ge x t.length with hx | hx
  · exfalso
    obtain ⟨⟨s, m, hh, hm, hpm⟩, hc⟩ := (recvPositions_get t' p k x).mp h'
    have hm' : t[x]? = some (.recv s m hh) := by
      obtain ⟨u, rfl⟩ := hp; rwa [List.getElem?_append_left hx] at hm
    have hc' : ((recvMsgs (t.take x)).filter p).length = k := by
      obtain ⟨u, rfl⟩ := hp; rwa [List.take_append_of_le_length (by omega)] at hc
    have := (recvPositions_get t p k x).mpr ⟨⟨s, m, hh, hm', hpm⟩, hc'⟩
    rw [h] at this; cases this
  · exact hx

theorem ownWindow_prefix {t t' : Trace} (hp : t <+: t') {k a e : Nat} (h : ownWindow t k = some (a, e)) :
    ∃ e', ownWindow t' k = some (a, e') ∧ e ≤ e' := by
  unfold ownWindow at h ⊢
  cases ha : (sendPositions t isKexinitMsg)[k]? with
  | none => rw [ha] at h; cases h
  | some a' =>
    rw [ha] at h
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rw [sendPositions_get_prefix hp _ ha]
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, true_and, exists_eq_left']
    cases hn : (sendPositions t isNewkeysMsg)[k]? with
    | some x => rw [sendPositions_get_prefix hp _ hn]; simp
    | none =>
      simp only [Option.getD_none]
      cases hn' : (sendPositions t' isNewkeysMsg)[k]? with
      | none => simp; exact hp.length_le
      | some x => simpa using sendPositions_none_prefix hp _ hn hn'

theorem peerWindow_prefix {t t' : Trace} (hp : t <+: t') {k a e : Nat} (h : peerWindow t k = some (a, e)) :
    ∃ e', peerWindow t' k = some (a, e') ∧ e ≤ e' := by
  unfold peerWindow at h ⊢
  cases ha : (recvPositions t isKexinitMsg)[k]? with
  | none => rw [ha] at h; cases h
  | some a' =>
    rw [ha] at h
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rw [recvPositions_get_prefix hp _ ha]
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, true_and, exists_eq_left']
    cases hn : (recvPositions t isNewkeysMsg)[k]? with
    | some x => rw [recvPositions_get_prefix hp _ hn]; simp
    | none =>
      simp only [Option.getD_none]
      cases hn' : (recvPositions t' isNewkeysMsg)[k]? with
      | none => simp; exact hp.length_le
      | some x => simpa using recvPositions_none_prefix hp _ hn hn'

theorem pairKnownAt_prefix {t t' : Trace} (hp : t <+: t') {k i : Nat} (h : pairKnownAt t k = some i) :
    pairKnownAt t' k = some i := by
  unfold pairKnownAt at h ⊢
  cases ho : ownWindow t k with
  | none => rw [ho] at h; cases h
  | some o =>
    cases hq : peerWindow t k with
    | none => rw [ho, hq] at h; cases h
    | some q =>
      obtain ⟨e', he', -⟩ := ownWindow_prefix hp ho
      obtain ⟨f', hf', -⟩ := peerWindow_prefix hp hq
      rw [ho, hq] at h
      rw [he', hf']
      exact h

theorem nextSend_prefix {t t' : Trace} (hp : t <+: t') {j i : Nat} {m : Msg} (h : nextSend t j = some (i, m)) :
    nextSend t' j = some (i, m) := by
  obtain ⟨h1, h2, h3⟩ := (nextSend_iff t j i m).mp h
  have hi := lt_of_getElem?_some h2
  obtain ⟨u, rfl⟩ := hp
  refine (nextSend_iff _ j i m).mpr ⟨h1, by rw [List.getElem?_append_left hi]; exact h2, fun y m' hy hyi => ?_⟩
  rw [List.getElem?_append_left (by omega)]
  exact h3 y m' hy hyi

theorem methodSentIn_prefix {t t' : Trace} (hp : t <+: t') (side : Side) {k j : Nat} {m : Msg}
    (hk : (kexPairMsgs side t k).isSome = true) (h : (j, m) ∈ methodSentIn side t k) :
    (j, m) ∈ methodSentIn side t' k := by
  obtain ⟨⟨a, e⟩, hw, hs, hg⟩ := (mem_methodSentIn side t k j m).mp h
  obtain ⟨hj, haj, hje⟩ := (mem_sentIn t _ j m).mp hs
  obtain ⟨e', hw', hee⟩ := ownWindow_prefix hp hw
  refine (mem_methodSentIn side t' k j m).mpr ⟨(a, e'), hw', ?_, ?_⟩
  · refine (mem_sentIn t' _ j m).mpr ⟨?_, haj, by simp at hje ⊢; omega⟩
    exact Witness.getElem?_of_prefix hp hj
  · intro hg'
    rw [ownGuessWrong_prefix hp side hk] at hg'
    have hne := hg hg'
    cases hn : nextSend t a with
    | none =>
      exfalso
      exact (nextSend_none t a).mp hn j m haj hj
    | some r =>
      rw [hn] at hne
      simp only at hne ⊢
      rw [nextSend_prefix hp hn]
      exact hne

/-! ## Windows that cover a position -/

theorem pos_of_count {l : List Msg} {p : Msg → Bool} (h : 1 ≤ (l.filter p).length) : ∃ m ∈ l, p m = true := by
  cases hl : l.filter p with
  | nil => rw [hl] at h; simp at h
  | cons x _ =>
    have : x ∈ l.filter p := by rw [hl]; simp
    exact ⟨x, (List.mem_filter.mp this).1, (List.mem_filter.mp this).2⟩

/-- A receive after one received KEXINIT and before any received NEWKEYS lies
in the peer's window of the first key exchange. -/
theorem peer_window_covers (t : Trace) (i s : Nat) (m : Msg) (hh : Handling)
    (hi : t[i]? = some (.recv s m hh)) (hm : isNewkeysMsg m = false)
    (hn : ((recvMsgs (t.take i)).filter isNewkeysMsg).length = 0)
    (hk : 1 ≤ ((recvMsgs (t.take i)).filter isKexinitMsg).length) :
    ∃ p0 b, peerWindow t 0 = some (p0, b) ∧ p0 < i ∧ i < b := by
  have hlen : 0 < (recvPositions t isKexinitMsg).length := by
    rw [recvPositions_length]
    have := ((recvMsgs_take_prefix t i).filter isKexinitMsg).length_le
    omega
  obtain ⟨p0, hp0⟩ : ∃ p0, (recvPositions t isKexinitMsg)[0]? = some p0 :=
    ⟨_, List.getElem?_eq_getElem hlen⟩
  obtain ⟨-, hc0⟩ := (recvPositions_get t isKexinitMsg 0 p0).mp hp0
  have hpi : p0 < i := by
    rcases Nat.lt_or_ge p0 i with h | h
    · exact h
    · have := recv_count_mono_p t isKexinitMsg h; omega
  unfold peerWindow
  rw [hp0]
  refine ⟨p0, _, rfl, hpi, ?_⟩
  cases hx : (recvPositions t isNewkeysMsg)[0]? with
  | none => simpa using lt_of_getElem?_some hi
  | some x =>
    simp only [Option.getD_some]
    obtain ⟨⟨sx, mx, hhx, hmx, hkx⟩, -⟩ := (recvPositions_get t isNewkeysMsg 0 x).mp hx
    rcases Nat.lt_trichotomy x i with h | h | h
    · have h1 := recv_count_mono_p t isNewkeysMsg (show x + 1 ≤ i by omega)
      rw [recv_count_at hmx] at h1
      simp [List.filter_append, hkx] at h1
      omega
    · subst h; rw [hi] at hmx; simp at hmx; obtain ⟨-, rfl, -⟩ := hmx; rw [hm] at hkx; cases hkx
    · exact h

/-- A send after one sent KEXINIT and before any sent NEWKEYS lies in the
sender's own window of the first key exchange. -/
theorem own_window_covers (t : Trace) (j : Nat) (m : Msg)
    (hj : t[j]? = some (.send m)) (hm : isNewkeysMsg m = false)
    (hn : ((sentMsgs (t.take j)).filter isNewkeysMsg).length = 0)
    (hk : 1 ≤ ((sentMsgs (t.take j)).filter isKexinitMsg).length) :
    ∃ a e, ownWindow t 0 = some (a, e) ∧ a < j ∧ j < e := by
  have hlen : 0 < (sendPositions t isKexinitMsg).length := by
    rw [sendPositions_length]
    have := ((sentMsgs_take_prefix t j).filter isKexinitMsg).length_le
    omega
  obtain ⟨a, ha⟩ : ∃ a, (sendPositions t isKexinitMsg)[0]? = some a :=
    ⟨_, List.getElem?_eq_getElem hlen⟩
  obtain ⟨-, hc0⟩ := (sendPositions_get t isKexinitMsg 0 a).mp ha
  have haj : a < j := by
    rcases Nat.lt_or_ge a j with h | h
    · exact h
    · have := sent_count_mono_p t isKexinitMsg h; omega
  unfold ownWindow
  rw [ha]
  refine ⟨a, _, rfl, haj, ?_⟩
  cases hx : (sendPositions t isNewkeysMsg)[0]? with
  | none => simpa using lt_of_getElem?_some hj
  | some x =>
    simp only [Option.getD_some]
    obtain ⟨⟨mx, hmx, hkx⟩, -⟩ := (sendPositions_get t isNewkeysMsg 0 x).mp hx
    rcases Nat.lt_trichotomy x j with h | h | h
    · have h1 := sent_count_mono_p t isNewkeysMsg (show x + 1 ≤ j by omega)
      rw [sent_count_at hmx] at h1
      simp [List.filter_append, hkx] at h1
      omega
    · subst h; rw [hj] at hmx; simp at hmx; subst hmx; rw [hm] at hkx; cases hkx
    · exact h

/-- A peer window that starts before a position with at most one KEXINIT
received before it is the window of the first key exchange. -/
theorem peer_window_index (t : Trace) (k x y i : Nat) (hw : peerWindow t k = some (x, y)) (hxi : x < i)
    (h1 : ((recvMsgs (t.take i)).filter isKexinitMsg).length ≤ 1) : k = 0 := by
  unfold peerWindow at hw
  cases hx : (recvPositions t isKexinitMsg)[k]? with
  | none => rw [hx] at hw; cases hw
  | some x' =>
    rw [hx] at hw
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hw
    obtain ⟨rfl, -⟩ := hw
    obtain ⟨⟨s, m, hh, hm, hk⟩, hc⟩ := (recvPositions_get t isKexinitMsg k x').mp hx
    have := recv_count_mono_p t isKexinitMsg (show x' + 1 ≤ i by omega)
    rw [recv_count_at hm] at this
    simp [List.filter_append, hk, hc] at this
    omega

theorem sendPositions_lt {t : Trace} {p : Msg → Bool} {k x x0 : Nat} (hk : 0 < k)
    (h : (sendPositions t p)[k]? = some x) (h0 : (sendPositions t p)[0]? = some x0) : x0 < x := by
  obtain ⟨⟨m, hm, hpm⟩, hc⟩ := (sendPositions_get t p k x).mp h
  obtain ⟨⟨m0, hm0, hpm0⟩, hc0⟩ := (sendPositions_get t p 0 x0).mp h0
  rcases Nat.lt_or_ge x0 x with h' | h'
  · exact h'
  · have := sent_count_mono_p t p h'; omega

theorem recvPositions_lt {t : Trace} {p : Msg → Bool} {k x x0 : Nat} (hk : 0 < k)
    (h : (recvPositions t p)[k]? = some x) (h0 : (recvPositions t p)[0]? = some x0) : x0 < x := by
  obtain ⟨⟨s, m, hh, hm, hpm⟩, hc⟩ := (recvPositions_get t p k x).mp h
  obtain ⟨⟨s0, m0, hh0, hm0, hpm0⟩, hc0⟩ := (recvPositions_get t p 0 x0).mp h0
  rcases Nat.lt_or_ge x0 x with h' | h'
  · exact h'
  · have := recv_count_mono_p t p h'; omega

/-- Both KEXINITs of exchange k are known later than those of exchange 0. -/
theorem pairKnownAt_index {t : Trace} {k i : Nat} (h : pairKnownAt t k = some i) (h0 : pairKnownAt t 0 = some i) :
    k = 0 := by
  rcases Nat.eq_zero_or_pos k with hk | hk
  · exact hk
  exfalso
  unfold pairKnownAt ownWindow peerWindow at h h0
  cases a0 : (sendPositions t isKexinitMsg)[0]? <;> cases b0 : (recvPositions t isKexinitMsg)[0]? <;>
    cases ak : (sendPositions t isKexinitMsg)[k]? <;> cases bk : (recvPositions t isKexinitMsg)[k]? <;>
    simp_all
  rename_i x0 y0 xk yk
  have := sendPositions_lt hk ak a0
  have := recvPositions_lt hk bk b0
  omega

/-! ## What a payload's decoding says about its context -/

theorem kexinit_of_msgNum (ctx : Ctx) (m : Msg) (hd : decodeMsg ctx (encodeMsg m) = .ok m)
    (hn : msgNum m = 20) : isKexinitMsg m = true := by
  cases m with
  | kexinit k => rfl
  | unrecognized n b =>
    have hn' : n = 20 := by
      simp [msgNum, encodeMsg] at hn
      exact MessageWireProps.u8 hn
    subst hn'
    exfalso
    simp only [encodeMsg, List.singleton_append] at hd
    rw [WireProps.decodeMsg_cons, MessageWireProps.run'_ok] at hd
    obtain ⟨r, hd⟩ := hd
    rw [show pBody ctx 20 = (do
      let cookie ← pTake 16
      let kex ← pNameList; let hk ← pNameList
      let ec ← pNameList; let es ← pNameList
      let mc ← pNameList; let ms ← pNameList
      let cc ← pNameList; let cs ← pNameList
      let lc ← pNameList; let ls ← pNameList
      let f ← pBool; let r ← pU32; pEnd
      pure (Msg.kexinit ⟨cookie, kex, hk, ec, es, mc, ms, cc, cs, lc, ls, f, r⟩)) from rfl] at hd
    simp only [MessageWireProps.bind_ok, MessageWireProps.pure_ok] at hd
    simp at hd
  | _ => simp [msgNum, encodeMsg] at hn

/-- A KEX_ECDH_INIT decodes as itself only in an ECDH exchange (RFC 5656
§7.1), and a group exchange request only in a group exchange (RFC 4419
§5). -/
theorem kex_ctx_of_decode (ctx : Ctx) (m : Msg) (hd : decodeMsg ctx (encodeMsg m) = .ok m) :
    ((∃ q, m = .kexEcdhInit q) → ctx.kex = some .ecdh) ∧
    ((∃ n, m = .kexGexRequestOld n) ∨ (∃ a n b, m = .kexGexRequest a n b) → ctx.kex = some .gex) := by
  obtain ⟨kex, auth, ct⟩ := ctx
  constructor
  · rintro ⟨q, rfl⟩
    simp only [encodeMsg, List.singleton_append] at hd
    rw [WireProps.decodeMsg_cons, MessageWireProps.run'_ok] at hd
    obtain ⟨r, hd⟩ := hd
    rcases kex with _ | k
    · rw [show pBody ⟨none, auth, ct⟩ 30 = (do let r ← pRest; pure (Msg.unrecognized 30 r)) from rfl] at hd
      simp only [MessageWireProps.bind_ok, MessageWireProps.pure_ok] at hd
      simp at hd
    · cases k
      · rw [show pBody ⟨some .dh, auth, ct⟩ 30 = (do let e ← pMpint; pEnd; pure (Msg.kexdhInit e))
          from rfl] at hd
        simp only [MessageWireProps.bind_ok, MessageWireProps.pure_ok] at hd
        simp at hd
      · rfl
      · rw [show pBody ⟨some .gex, auth, ct⟩ 30 = (do let m ← pU32; pEnd; pure (Msg.kexGexRequestOld m))
          from rfl] at hd
        simp only [MessageWireProps.bind_ok, MessageWireProps.pure_ok] at hd
        simp at hd
      · rw [show pBody ⟨some .other, auth, ct⟩ 30 = (do let r ← pRest; pure (Msg.unrecognized 30 r))
          from rfl] at hd
        simp only [MessageWireProps.bind_ok, MessageWireProps.pure_ok] at hd
        simp at hd
  · rintro (⟨n, rfl⟩ | ⟨a, n, b, rfl⟩)
    · simp only [encodeMsg, List.singleton_append] at hd
      rw [WireProps.decodeMsg_cons, MessageWireProps.run'_ok] at hd
      obtain ⟨r, hd⟩ := hd
      rcases kex with _ | k
      · rw [show pBody ⟨none, auth, ct⟩ 30 = (do let r ← pRest; pure (Msg.unrecognized 30 r)) from rfl] at hd
        simp only [MessageWireProps.bind_ok, MessageWireProps.pure_ok] at hd
        simp at hd
      · cases k
        · rw [show pBody ⟨some .dh, auth, ct⟩ 30 = (do let e ← pMpint; pEnd; pure (Msg.kexdhInit e))
            from rfl] at hd
          simp only [MessageWireProps.bind_ok, MessageWireProps.pure_ok] at hd
          simp at hd
        · rw [show pBody ⟨some .ecdh, auth, ct⟩ 30 = (do let q ← pStr; pEnd; pure (Msg.kexEcdhInit q))
            from rfl] at hd
          simp only [MessageWireProps.bind_ok, MessageWireProps.pure_ok] at hd
          simp at hd
        · rfl
        · rw [show pBody ⟨some .other, auth, ct⟩ 30 = (do let r ← pRest; pure (Msg.unrecognized 30 r))
            from rfl] at hd
          simp only [MessageWireProps.bind_ok, MessageWireProps.pure_ok] at hd
          simp at hd
    · simp only [encodeMsg, List.append_assoc, List.cons_append] at hd
      rw [WireProps.decodeMsg_cons, MessageWireProps.run'_ok] at hd
      obtain ⟨r, hd⟩ := hd
      by_cases hg : kex = some .gex
      · exact hg
      · exfalso
        rw [show pBody ⟨kex, auth, ct⟩ 34 = (if kex = some .gex then do
            let a ← pU32; let m ← pU32; let b ← pU32; pEnd; pure (Msg.kexGexRequest a m b)
          else do let r ← pRest; pure (Msg.unrecognized 34 r)) from rfl] at hd
        rw [ite_eq_right_of_eq_false _ _ (eq_false hg)] at hd
        simp only [MessageWireProps.bind_ok, MessageWireProps.pure_ok] at hd
        simp at hd

/-! ## The payloads behind the receive events -/

theorem indexedFrom_append {α : Type} (k : Nat) (A B : List α) :
    indexedFrom k (A ++ B) = indexedFrom k A ++ indexedFrom (k + A.length) B := by
  induction A generalizing k with
  | nil => simp [indexedFrom]
  | cons x A ih => simp [indexedFrom, ih]; congr 1; omega

theorem evs_length (f : Nat × Ev → Option (Nat × Nat × Msg))
    (hf : ∀ i s m h, f (i, .recv s m h) = some (i, s, m)) (hs : ∀ i m, f (i, .send m) = none)
    (hc : ∀ i, f (i, .closed) = none) (k : Nat) (A : Trace) :
    ((indexedFrom k A).filterMap f).length = (recvMsgs A).length := by
  induction A generalizing k with
  | nil => rfl
  | cons e A ih =>
    cases e with
    | send m => simp [indexedFrom, hs, ih, recvMsgs_send]
    | closed => simp [indexedFrom, hc, ih, recvMsgs_closed]
    | recv s m h => simp [indexedFrom, hf, ih, recvMsgs_recv]

theorem evs_at (f : Nat × Ev → Option (Nat × Nat × Msg))
    (hf : ∀ i s m h, f (i, .recv s m h) = some (i, s, m)) (hs : ∀ i m, f (i, .send m) = none)
    (hc : ∀ i, f (i, .closed) = none) (t : Trace) (i s : Nat) (m : Msg) (hh : Handling)
    (hi : t[i]? = some (.recv s m hh)) :
    ((indexed t).filterMap f)[(recvMsgs (t.take i)).length]? = some (i, s, m) := by
  obtain ⟨A, B, rfl, rfl⟩ := split_at hi
  rw [List.take_left' rfl]
  unfold indexed
  rw [indexedFrom_append, List.filterMap_append, List.getElem?_append_right
    (by rw [evs_length f hf hs hc])]
  rw [evs_length f hf hs hc]
  simp [indexedFrom, hf]

/-- A receive event's message is the decoding, in its context, of the
payload received there, or, at the packet after a wrong guess, that payload
as an unrecognized message (`RecvMatches`). -/
theorem recv_payload (c : Conn) (hR : RecvMatches c) (i s : Nat) (m : Msg) (hh : Handling)
    (hi : c.trace[i]? = some (.recv s m hh)) :
    ∃ p, (wrongGuessAt c.side c.trace i = true ∧ m = .unrecognized (p.headD 0) p.tail) ∨
      (wrongGuessAt c.side c.trace i = false ∧ decodeMsg (recvPayloadCtxAt c.side c.trace i p) p = .ok m) := by
  have he := evs_at (fun (i, e) => match e with
    | .recv s m _ => some (i, s, m)
    | _ => none) (fun _ _ _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl) c.trace i s m hh hi
  obtain ⟨-, p, -, hp⟩ := hR.1 _ i s m he
  refine ⟨p, ?_⟩
  cases hw : wrongGuessAt c.side c.trace i
  · rw [hw] at hp; exact Or.inr ⟨rfl, hp⟩
  · rw [hw] at hp; exact Or.inl ⟨rfl, hp⟩

theorem recvPayloadCtxAt_kex (side : Side) (t : Trace) (i : Nat) (p : Bytes) :
    (recvPayloadCtxAt side t i p).kex = (recvCtxAt side t i).kex := by
  unfold recvPayloadCtxAt
  split
  · split <;> rfl
  · rfl

/-! ## The sender's first NEWKEYS follows its first KEXINIT -/

/-- RFC 4253 §7.3: NEWKEYS is sent only inside a key exchange window, so a
sender that keeps the window rule, and whose messages numbered 20 are
KEXINITs, has sent a KEXINIT before any NEWKEYS. -/
theorem kexinit_before_newkeys (A B : List Msg) (h : kexWindowOk false (A ++ .newkeys :: B) = true)
    (h20 : ∀ m ∈ A, msgNum m = 20 → isKexinitMsg m = true) : 1 ≤ (A.filter isKexinitMsg).length := by
  induction A with
  | nil => simp [kexWindowOk, msgNum_newkeys] at h
  | cons m A ih =>
    simp only [List.cons_append, kexWindowOk] at h
    by_cases hm : msgNum m = 20
    · have := h20 m (by simp) hm
      simp [this]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hm)] at h
      simp only [Bool.and_eq_true] at h
      have := ih h.2 (fun x hx => h20 x (by simp [hx]))
      rw [List.filter_cons]
      split
      · simp
      · exact this

/-! ## Conforming parties -/

/-- A party's connection in an execution meets `ConnOk` at moments as late
as one likes. -/
def Conforms (side : Side) (E : Env) {T : Party} (b : Behaviour T) : Prop :=
  ∀ n, ∃ m, n ≤ m ∧ ∃ c sb rb, c.side = side ∧ c.trace = b.tr m ∧ ConnOk E c sb rb

/-- The parts of `ConnOk` the key exchange runs on. -/
theorem connOk_parts {E : Env} {c : Conn} {sb rb : Bytes} (h : ConnOk E c sb rb) :
    RecvMatches c ∧ MaySendTraceOk c.side c.trace ∧ KexWindowOk (sentMsgs c.trace) ∧ HandlingOk E.P c ∧
      ∀ k, OwnGuessOk c.side c.trace k ∧ DhExchangeOk E.P c k := by
  unfold ConnOk at h
  obtain ⟨_, _, _, -, -, -, -, -, h6, -, h8, -, h10, -, -, h13, -, -, h16, -⟩ := h
  exact ⟨h6, h8, h10, h13, fun k => ⟨(h16 k).1, (h16 k).2.2.2.1⟩⟩

/-- An obligation owed from a moment on is met after a finite time, or the
connection closes. -/
theorem discharged_along {T : Party} (b : Behaviour T) (o : Obligation) (hO : Obliged T o) (fair : b.Acts)
    (n i : Nat) (hstay : ∀ m, n ≤ m → o.owed (b.tr m) i) :
    ∃ m, n ≤ m ∧ (o.met (b.tr m) i ∨ ¬ NoDisconnect (b.tr m)) := by
  rcases b.discharges o hO fair with ⟨N, hN, hfin⟩ | h
  · refine ⟨max n N, Nat.le_max_left _ _, ?_⟩
    rw [hN _ (Nat.le_max_right _ _)]
    have ho := hstay (max n N) (Nat.le_max_left _ _)
    rw [hN _ (Nat.le_max_right _ _)] at ho
    rcases hfin with hc | ⟨-, hmet⟩
    · exact Or.inr hc
    · exact Or.inl (hmet i ho)
  · exact h n i (hstay n le_rfl)

theorem closing_closed {t : Trace} {j : Nat} (h : isClosingAt t j = true) : ¬ NoDisconnect t := by
  intro hn
  unfold isClosingAt isDisconnectSendAt at h
  cases hj : t[j]? with
  | none => rw [hj] at h; simp at h
  | some e =>
    rw [hj] at h
    have he := hn e (List.mem_of_getElem? hj)
    cases e with
    | send m => cases m <;> simp_all [isDisconnectMsg]
    | recv => simp at h
    | closed => exact he

/-- Strict KEX §3.2: a conforming party that refused a message for strict
KEX closes the connection after a finite time. -/
theorem strict_refusal_closes {T : Party} {side : Side} {P : Prims} {A : AuthPolicy} (b : Behaviour T)
    (hT : PartyLive side P A T) (fair : b.Acts) (n i s : Nat) (m : Msg)
    (h : (b.tr n)[i]? = some (.recv s m (.refused .strictKex))) :
    ∃ k, n ≤ k ∧ ¬ NoDisconnect (b.tr k) := by
  have hO : Obliged T strictKexObligation := by
    obtain ⟨-, -, -, -, -, -, -, -, -, hO, -, -, -, -, -, -, -, -, -, -, -⟩ := hT; exact hO
  obtain ⟨k, hk, hr⟩ := discharged_along b strictKexObligation hO fair n i
    (fun k hk => ⟨s, m, prefix_getElem? (b.prefix_of_le hk) h⟩)
  rcases hr with ⟨j, -, hj⟩ | hc
  · exact ⟨k, hk, closing_closed hj⟩
  · exact ⟨k, hk, hc⟩

/-! ## First KEXINITs -/

theorem ownKexinit_of_first {t : Trace} {a : Nat} {ka : KexInit}
    (ha : (sendPositions t isKexinitMsg)[0]? = some a) (hk : t[a]? = some (.send (.kexinit ka))) :
    ownKexinit t 0 = some ka := by
  obtain ⟨-, hc⟩ := (sendPositions_get t isKexinitMsg 0 a).mp ha
  obtain ⟨A, B, rfl, rfl⟩ := split_at hk
  rw [List.take_left' rfl] at hc
  have h0 := filter_length_eq_zero hc
  unfold ownKexinit
  rw [sentMsgs_append, sentMsgs_send, List.filterMap_append]
  have : (sentMsgs A).filterMap kexinitOf = [] := by
    rw [List.filterMap_eq_nil_iff]
    intro m hm
    have := h0 m hm
    cases m <;> simp_all [isKexinitMsg, kexinitOf]
  rw [this]
  rfl

theorem recvSeqMsgs_snd (t : Trace) : (recvSeqMsgs t).map Prod.snd = recvMsgs t := by
  induction t with
  | nil => rfl
  | cons e t ih => cases e <;> simp_all [recvSeqMsgs, recvMsgs]

theorem peerKexinit_of_first {t : Trace} {i s : Nat} {kp : KexInit} {hh : Handling}
    (hi : t[i]? = some (.recv s (.kexinit kp) hh))
    (h0 : ((recvMsgs (t.take i)).filter isKexinitMsg).length = 0) : peerKexinit t 0 = some (s, kp) := by
  obtain ⟨A, B, rfl, rfl⟩ := split_at hi
  rw [List.take_left' rfl] at h0
  have hz := filter_length_eq_zero h0
  unfold peerKexinit
  have hA : recvSeqMsgs (A ++ .recv s (.kexinit kp) hh :: B) =
      recvSeqMsgs A ++ (s, .kexinit kp) :: recvSeqMsgs B := by
    simp [recvSeqMsgs, List.filterMap_append]
  rw [hA, List.filterMap_append]
  have : (recvSeqMsgs A).filterMap (fun (p : Nat × Msg) => (kexinitOf p.2).map (fun ki => (p.1, ki))) = [] := by
    rw [List.filterMap_eq_nil_iff]
    rintro ⟨s', m⟩ hm
    have hm' : m ∈ recvMsgs A := by
      rw [← recvSeqMsgs_snd]; exact List.mem_map.mpr ⟨(s', m), hm, rfl⟩
    have := hz m hm'
    cases m <;> simp_all [isKexinitMsg, kexinitOf]
  rw [this]
  rfl

/-! ## Delivery to a conforming receiver -/

/-- A KEXDH_INIT, KEXDH_REPLY or NEWKEYS that a sender sent in its first
window, after its KEXINIT and before any NEWKEYS, reaches a conforming
receiver, which processes it; unless a party closes the connection, or the
receiver is the client and refuses a KEXDH_REPLY because the key exchange
failed (RFC 4253 §8 step 3). The receiver's own conditions, that the packet
is not the one after a wrong guess and that its DH value is in range, are
premises at the receiver. -/
theorem deliver_handle {TA TB : Party} {sideB : Side} {PB : Prims} {AB : AuthPolicy} {EB : Env}
    (a : Behaviour TA) (b : Behaviour TB) (hs : Stream a b) (hd : Delivers a b)
    (hB : PartyLive sideB PB AB TB) (fairB : b.Acts) (hBc : Conforms sideB EB b)
    (n j : Nat) (m : Msg) (hj : (a.tr n)[j]? = some (.send m))
    (hm : (∃ e, m = .kexdhInit e) ∨ (∃ k f g, m = .kexdhReply k f g) ∨ m = .newkeys)
    (hsend : senderOf m = none ∨ senderOf m = some (otherSide sideB))
    (hn0 : ((sentMsgs ((a.tr n).take j)).filter isNewkeysMsg).length = 0)
    (hk1 : ((sentMsgs ((a.tr n).take j)).filter isKexinitMsg).length = 1)
    (hsv : m.SendValid)
    (hng : ∀ k i s hh, n ≤ k → (b.tr k)[i]? = some (.recv s m hh) →
      recvMsgs ((b.tr k).take i) = sentMsgs ((a.tr n).take j) → wrongGuessAt sideB (b.tr k) i = false)
    (hdv : ∀ k i s hh, n ≤ k → (b.tr k)[i]? = some (.recv s m hh) →
      recvMsgs ((b.tr k).take i) = sentMsgs ((a.tr n).take j) → ¬ DhValueBad sideB (b.tr k) i m) :
    ∃ k, n ≤ k ∧ (¬ NoDisconnect (b.tr k) ∨
      (∃ i s, (b.tr k)[i]? = some (.recv s m .processed) ∧
        recvMsgs ((b.tr k).take i) = sentMsgs ((a.tr n).take j)) ∨
      (sideB = .client ∧ (∃ i s, (b.tr k)[i]? = some (.recv s m (.refused .kexFailed)) ∧
        recvMsgs ((b.tr k).take i) = sentMsgs ((a.tr n).take j)) ∧
        ∃ k f g, m = .kexdhReply k f g)) := by
  obtain ⟨k, hk, hr⟩ := deliver a b hs hd n j m hj
  rcases hr with hc | ⟨i, s, hh, hi, hv⟩
  · exact ⟨k, hk, Or.inl hc⟩
  obtain ⟨k', hk', c, sb, rb, hside, htr, hok⟩ := hBc k
  obtain ⟨-, -, -, hH, -⟩ := connOk_parts hok
  have hpre := b.prefix_of_le hk'
  have hi' : (b.tr k')[i]? = some (.recv s m hh) := prefix_getElem? hpre hi
  have hv' : recvMsgs ((b.tr k').take i) = sentMsgs ((a.tr n).take j) := by
    rw [take_prefix_getElem? hpre hi]; exact hv
  have hnk := hk.trans hk'
  obtain ⟨hwin, -⟩ := recv_view (b.tr k') i (by rw [hv']; exact hn0) (by rw [hv']; exact hk1)
  have hc' : c.trace[i]? = some (.recv s m hh) := by rw [htr]; exact hi'
  have hres := handled EB.P c hH i s m hh hc' hm (by rw [hside]; exact hsend) (by rw [htr]; exact hwin)
    (by rw [hside, htr]; exact hng k' i s hh hnk hi' hv') hsv (by rw [hside, htr]; exact hdv k' i s hh hnk hi' hv')
  rcases hres with rfl | rfl | ⟨hcl, rfl, hrep⟩
  · exact ⟨k', hnk, Or.inr (Or.inl ⟨i, s, hi', hv'⟩)⟩
  · obtain ⟨k'', hk'', hc⟩ := strict_refusal_closes b hB fairB k' i s m hi'
    exact ⟨k'', hnk.trans hk'', Or.inl hc⟩
  · exact ⟨k', hnk, Or.inr (Or.inr ⟨by rw [← hside]; exact hcl, ⟨i, s, hi', hv'⟩, hrep⟩)⟩

/-! ## The first KEXINITs -/

theorem first_send_pos {t : Trace} (h : ∃ ki, Ev.send (.kexinit ki) ∈ t) :
    ∃ a k, (sendPositions t isKexinitMsg)[0]? = some a ∧ t[a]? = some (.send (.kexinit k)) := by
  obtain ⟨ki, hki⟩ := h
  have hpos : 0 < (sendPositions t isKexinitMsg).length := by
    rw [sendPositions_length]
    have : Msg.kexinit ki ∈ (sentMsgs t).filter isKexinitMsg :=
      List.mem_filter.mpr ⟨mem_sentMsgs.mpr hki, rfl⟩
    exact List.length_pos_of_mem this
  obtain ⟨a, ha⟩ : ∃ a, (sendPositions t isKexinitMsg)[0]? = some a :=
    ⟨_, List.getElem?_eq_getElem hpos⟩
  obtain ⟨⟨m, hm, hk⟩, -⟩ := (sendPositions_get t isKexinitMsg 0 a).mp ha
  cases m with
  | kexinit k => exact ⟨a, k, ha, hm⟩
  | _ => cases hk

/-- What both parties know once their first KEXINITs have crossed: each
side's first KEXINIT, at its first KEXINIT position, and the peer's first
KEXINIT received. -/
def Firsts {C S : Party} (x : Exec C S) (n : Nat) (kc ks : KexInit) (aC aS : Nat) : Prop :=
  (sendPositions (x.client.tr n) isKexinitMsg)[0]? = some aC ∧
  (x.client.tr n)[aC]? = some (.send (.kexinit kc)) ∧
  (sendPositions (x.server.tr n) isKexinitMsg)[0]? = some aS ∧
  (x.server.tr n)[aS]? = some (.send (.kexinit ks)) ∧
  (∃ s, peerKexinit (x.server.tr n) 0 = some (s, kc)) ∧
  (∃ s, peerKexinit (x.client.tr n) 0 = some (s, ks))

theorem Firsts.later {C S : Party} {x : Exec C S} {n n' : Nat} {kc ks : KexInit} {aC aS : Nat}
    (h : Firsts x n kc ks aC aS) (hn : n ≤ n') : Firsts x n' kc ks aC aS := by
  obtain ⟨h1, h2, h3, h4, ⟨s1, h5⟩, ⟨s2, h6⟩⟩ := h
  have pc := x.client.prefix_of_le hn
  have ps := x.server.prefix_of_le hn
  exact ⟨sendPositions_get_prefix pc _ h1, prefix_getElem? pc h2, sendPositions_get_prefix ps _ h3,
    prefix_getElem? ps h4, ⟨s1, peerKexinit_prefix ps h5⟩, ⟨s2, peerKexinit_prefix pc h6⟩⟩

theorem Firsts.pairC {C S : Party} {x : Exec C S} {n : Nat} {kc ks : KexInit} {aC aS : Nat}
    (h : Firsts x n kc ks aC aS) : kexPairMsgs .client (x.client.tr n) 0 = some (kc, ks) := by
  obtain ⟨h1, h2, -, -, -, ⟨s2, h6⟩⟩ := h
  unfold kexPairMsgs
  rw [ownKexinit_of_first h1 h2, h6]
  rfl

theorem Firsts.pairS {C S : Party} {x : Exec C S} {n : Nat} {kc ks : KexInit} {aC aS : Nat}
    (h : Firsts x n kc ks aC aS) : kexPairMsgs .server (x.server.tr n) 0 = some (kc, ks) := by
  obtain ⟨-, -, h3, h4, ⟨s1, h5⟩, -⟩ := h
  unfold kexPairMsgs
  rw [ownKexinit_of_first h3 h4, h5]
  rfl

/-- RFC 4253 §4.2, §7.1: after a finite time both first KEXINITs have been
sent and received, or a party has closed the connection. -/
theorem firsts {C S : Party} {PC PS : Prims} {AC AS : AuthPolicy} (x : Exec C S) (hf : x.Fair)
    (hC : PartyLive .client PC AC C) (hS : PartyLive .server PS AS S) :
    ∃ N, (¬ NoDisconnect (x.client.tr N) ∨ ¬ NoDisconnect (x.server.tr N)) ∨
      ∃ kc ks aC aS, Firsts x N kc ks aC aS := by
  obtain ⟨nC, hC1⟩ := kexinit_sent x.client hC hf.clientActs
  obtain ⟨nS, hS1⟩ := kexinit_sent x.server hS hf.serverActs
  rcases hC1 with hC1 | hc
  swap
  · exact ⟨nC, Or.inl (Or.inl hc)⟩
  rcases hS1 with hS1 | hc
  swap
  · exact ⟨nS, Or.inl (Or.inr hc)⟩
  obtain ⟨aC, kc, haC, hkC⟩ := first_send_pos hC1
  obtain ⟨aS, ks, haS, hkS⟩ := first_send_pos hS1
  obtain ⟨k1, hk1, hr1⟩ := deliver x.client x.server x.toServer hf.deliversToServer nC aC _ hkC
  rcases hr1 with hc | ⟨i1, s1, h1, hi1, hv1⟩
  · exact ⟨k1, Or.inl (Or.inr hc)⟩
  obtain ⟨k2, hk2, hr2⟩ := deliver x.server x.client x.toClient hf.deliversToClient nS aS _ hkS
  rcases hr2 with hc | ⟨i2, s2, h2, hi2, hv2⟩
  · exact ⟨k2, Or.inl (Or.inl hc)⟩
  have hp1 : peerKexinit (x.server.tr k1) 0 = some (s1, kc) := by
    refine peerKexinit_of_first hi1 ?_
    rw [hv1]; exact ((sendPositions_get _ _ 0 aC).mp haC).2
  have hp2 : peerKexinit (x.client.tr k2) 0 = some (s2, ks) := by
    refine peerKexinit_of_first hi2 ?_
    rw [hv2]; exact ((sendPositions_get _ _ 0 aS).mp haS).2
  let N := max (max nC nS) (max k1 k2)
  have l1 : nC ≤ N := by omega
  have l2 : nS ≤ N := by omega
  have l3 : k1 ≤ N := by omega
  have l4 : k2 ≤ N := by omega
  refine ⟨N, Or.inr ⟨kc, ks, aC, aS, ?_⟩⟩
  have pc := x.client.prefix_of_le l1
  have ps := x.server.prefix_of_le l2
  exact ⟨sendPositions_get_prefix pc _ haC, prefix_getElem? pc hkC, sendPositions_get_prefix ps _ haS,
    prefix_getElem? ps hkS, ⟨s1, peerKexinit_prefix (x.server.prefix_of_le l3) hp1⟩,
    ⟨s2, peerKexinit_prefix (x.client.prefix_of_le l4) hp2⟩⟩

/-! ## The negotiated method seen at a receive -/

theorem peerKexinit_pos {t : Trace} {x : Nat × KexInit} (h : peerKexinit t 0 = some x) :
    ∃ p, (recvPositions t isKexinitMsg)[0]? = some p := by
  have hpos : 0 < (recvPositions t isKexinitMsg).length := by
    rw [recvPositions_length]
    unfold peerKexinit at h
    have hm := List.mem_of_getElem? h
    obtain ⟨⟨s, m⟩, hm, hf⟩ := List.mem_filterMap.mp hm
    have hm' : m ∈ recvMsgs t := by
      rw [← recvSeqMsgs_snd]; exact List.mem_map.mpr ⟨(s, m), hm, rfl⟩
    have hk : isKexinitMsg m = true := by
      cases m <;> first | rfl | (simp [kexinitOf] at hf)
    exact List.length_pos_of_mem (List.mem_filter.mpr ⟨hm', hk⟩)
  exact ⟨_, List.getElem?_eq_getElem hpos⟩

theorem kexPairMsgs_take (side : Side) (t : Trace) (i k : Nat) :
    kexPairMsgs side (t.take i) k = none ∨ kexPairMsgs side (t.take i) k = kexPairMsgs side t k := by
  cases h : kexPairMsgs side (t.take i) k with
  | none => exact Or.inl rfl
  | some p => exact Or.inr (kexPairMsgs_prefix (List.take_prefix i t) side h).symm

/-- With no NEWKEYS received before position i, the exchange the peer is in
there is the first one, and its method is the negotiated one or not yet
known. -/
theorem recv_negAt {side : Side} {t : Trace} {i : Nat} {kc ks : KexInit} {n0 : Negotiated}
    (hp : kexPairMsgs side t 0 = some (kc, ks)) (hneg : negotiate rfcCaps kc ks = .ok n0)
    (h0 : (recvPositions (t.take i) isNewkeysMsg).length = 0) :
    negAt side (t.take i) (recvPositions (t.take i) isNewkeysMsg).length = none ∨
      negAt side (t.take i) (recvPositions (t.take i) isNewkeysMsg).length = some (.ok n0) := by
  rw [h0]
  unfold negAt
  rcases kexPairMsgs_take side t i 0 with h | h
  · rw [h]; exact Or.inl rfl
  · rw [h, hp]; exact Or.inr (show some (negotiate rfcCaps kc ks) = _ by rw [hneg])

theorem recvGroupAt_dh {side : Side} {t : Trace} {i : Nat} {kc ks : KexInit} {n0 : Negotiated} {G : DhGroup}
    (hp : kexPairMsgs side t 0 = some (kc, ks)) (hneg : negotiate rfcCaps kc ks = .ok n0)
    (hG : dhGroupOf n0.kex = some G) (h0 : (recvPositions (t.take i) isNewkeysMsg).length = 0)
    (G' : DhGroup) (h : recvGroupAt side t i = some G') : G' = G := by
  unfold recvGroupAt at h
  rcases recv_negAt hp hneg h0 with h1 | h1 <;> rw [h1] at h
  · cases h
  · simp only at h; rw [hG] at h; exact (Option.some.inj h).symm

theorem recvCtx_kex_dh {side : Side} {t : Trace} {i : Nat} {kc ks : KexInit} {n0 : Negotiated} {G : DhGroup}
    (hp : kexPairMsgs side t 0 = some (kc, ks)) (hneg : negotiate rfcCaps kc ks = .ok n0)
    (hG : dhGroupOf n0.kex = some G) (h0 : (recvPositions (t.take i) isNewkeysMsg).length = 0) :
    (recvCtxAt side t i).kex = none ∨ (recvCtxAt side t i).kex = some .dh := by
  unfold recvCtxAt
  dsimp only
  split
  · rcases recv_negAt hp hneg h0 with h1 | h1 <;> rw [h1]
    · exact Or.inl rfl
    · right
      simp [kexCtxOf, kexKind, hG]
  · exact Or.inl rfl

/-- In a DH exchange the server cannot receive a KEX_ECDH_INIT or a group
exchange request from the client: no payload decodes as one there, so the
server closes the connection. -/
theorem foreign_init_closes {C S : Party} {EC ES : Env} (x : Exec C S) (hf : x.Fair)
    (hCc : Conforms .client EC x.client) (hSc : Conforms .server ES x.server)
    {N : Nat} {kc ks : KexInit} {aC aS : Nat} (hF : Firsts x N kc ks aC aS)
    {n0 : Negotiated} {G : DhGroup} (hneg : negotiate rfcCaps kc ks = .ok n0) (hG : dhGroupOf n0.kex = some G)
    (m1 j : Nat) (hm1 : N ≤ m1) (msg : Msg) (hmsg : (j, msg) ∈ methodSentIn .client (x.client.tr m1) 0)
    (hk : (∃ q, msg = .kexEcdhInit q) ∨ (∃ n, msg = .kexGexRequestOld n) ∨ (∃ a n b, msg = .kexGexRequest a n b)) :
    ∃ k, m1 ≤ k ∧ ¬ NoDisconnect (x.server.tr k) := by
  obtain ⟨w, hw, hs, -⟩ := (mem_methodSentIn _ _ _ _ _).mp hmsg
  obtain ⟨hj, hwj, hje⟩ := (mem_sentIn _ _ _ _).mp hs
  obtain ⟨m1', hm1', c1, sb1, rb1, hside1, htr1, hok1⟩ := hCc m1
  obtain ⟨-, hMay1, hKW1, -, -⟩ := connOk_parts hok1
  have pc := x.client.prefix_of_le hm1'
  obtain ⟨e', hw', hee⟩ := ownWindow_prefix pc (show ownWindow (x.client.tr m1) 0 = some (w.1, w.2) from hw)
  have h21 : ∀ (y : Nat) (m : Msg), (x.client.tr m1')[y]? = some (Ev.send m) → msgNum m = 21 →
      isNewkeysMsg m = true := fun y m hy h' => by
    have := hMay1 y m (by rw [htr1]; exact hy)
    exact newkeys_of_msgNum _ m this.2 h'
  obtain ⟨hn0, hk1⟩ := sender_window (x.client.tr m1') (htr1 ▸ hKW1) h21 w.1 e' hw' j hwj (by omega)
  rw [take_prefix_getElem? pc hj] at hn0 hk1
  obtain ⟨k, hk', hr⟩ := deliver x.client x.server x.toServer hf.deliversToServer m1 j msg hj
  rcases hr with hc | ⟨i, s, hh, hi, hv⟩
  · exact ⟨k, hk', hc⟩
  exfalso
  obtain ⟨k2, hk2, c2, sb2, rb2, hside2, htr2, hok2⟩ := hSc k
  obtain ⟨hR2, -, -, -, -⟩ := connOk_parts hok2
  have ps := x.server.prefix_of_le hk2
  have hi2 : c2.trace[i]? = some (.recv s msg hh) := by rw [htr2]; exact prefix_getElem? ps hi
  have hv2 : recvMsgs (c2.trace.take i) = sentMsgs ((x.client.tr m1).take j) := by
    rw [htr2, take_prefix_getElem? ps hi]; exact hv
  obtain ⟨-, h0⟩ := recv_view c2.trace i (by rw [hv2]; exact hn0) (by rw [hv2]; exact hk1)
  have hp2 : kexPairMsgs .server c2.trace 0 = some (kc, ks) := by
    rw [htr2]; exact (hF.later (show N ≤ k2 by omega)).pairS
  obtain ⟨p, hp⟩ := recv_payload c2 hR2 i s msg hh hi2
  rcases hp with ⟨-, hu⟩ | ⟨-, hd⟩
  · rcases hk with ⟨q, rfl⟩ | ⟨n, rfl⟩ | ⟨a, n, b, rfl⟩ <;> cases hu
  · have hflat : MessageWireProps.Flat msg := by
      rcases hk with ⟨q, rfl⟩ | ⟨n, rfl⟩ | ⟨a, n, b, rfl⟩ <;> trivial
    have hpe := MessageWireProps.decode_exact _ p msg hd hflat
    rw [hpe] at hd
    have hctx := kex_ctx_of_decode _ msg hd
    rw [recvPayloadCtxAt_kex, hside2] at hctx
    rcases recvCtx_kex_dh hp2 hneg hG h0 with hx | hx
    · rcases hk with ⟨q, rfl⟩ | hgx
      · rw [hctx.1 ⟨q, rfl⟩] at hx; cases hx
      · rw [hctx.2 hgx] at hx; cases hx
    · rcases hk with ⟨q, rfl⟩ | hgx
      · rw [hctx.1 ⟨q, rfl⟩] at hx; cases hx
      · rw [hctx.2 hgx] at hx; cases hx

/-! ## The client's KEXDH_INIT -/

theorem negAt_of_pair {side : Side} {t : Trace} {kc ks : KexInit} (h : kexPairMsgs side t 0 = some (kc, ks)) :
    negAt side t 0 = some (negotiate rfcCaps kc ks) := by
  unfold negAt; rw [h]; rfl

/-- RFC 4253 §8 step 1: once a DH group method is negotiated, the client
sends a KEXDH_INIT that counts, or the connection is closed. -/
theorem client_init {C S : Party} {PC : Prims} {AC : AuthPolicy} {EC ES : Env}
    (x : Exec C S) (hf : x.Fair) (hC : PartyLive .client PC AC C)
    (hCc : Conforms .client EC x.client) (hSc : Conforms .server ES x.server)
    {N : Nat} {kc ks : KexInit} {aC aS : Nat} (hF : Firsts x N kc ks aC aS)
    {n0 : Negotiated} {G : DhGroup} (hneg : negotiate rfcCaps kc ks = .ok n0) (hG : dhGroupOf n0.kex = some G) :
    ∃ m, N ≤ m ∧ ((¬ NoDisconnect (x.client.tr m) ∨ ¬ NoDisconnect (x.server.tr m)) ∨
      ∃ j e, (j, e) ∈ effectiveInits .client (x.client.tr m) 0) := by
  have hO : Obliged C (dhInitObligation .client) := by
    obtain ⟨-, -, -, -, -, -, -, hO, -, -, -, -, -, -, -, -, -, -, -, -, -⟩ := hC; exact hO
  have hF' := hF
  obtain ⟨h1, -, -, -, -, ⟨s2, h6⟩⟩ := hF'
  obtain ⟨p, hp⟩ := peerKexinit_pos h6
  have hpk : ∃ i0, pairKnownAt (x.client.tr N) 0 = some i0 := by
    unfold pairKnownAt ownWindow peerWindow
    rw [h1, hp]
    exact ⟨_, rfl⟩
  obtain ⟨i0, hi0⟩ := hpk
  have hstay : ∀ m, N ≤ m → (dhInitObligation .client).owed (x.client.tr m) i0 := by
    intro m hm
    refine ⟨rfl, 0, n0, pairKnownAt_prefix (x.client.prefix_of_le hm) hi0, ?_, Or.inl (by simp [hG])⟩
    rw [negAt_of_pair (hF.later hm).pairC, hneg]
  obtain ⟨m1, hm1, hr⟩ := discharged_along x.client _ hO hf.clientActs N i0 hstay
  rcases hr with ⟨k, hk, hl⟩ | hc
  swap
  · exact ⟨m1, hm1, Or.inl (Or.inl hc)⟩
  have hk0 : k = 0 := pairKnownAt_index hk (pairKnownAt_prefix (x.client.prefix_of_le hm1) hi0)
  subst hk0
  rcases hl with hl | hl | hl
  · obtain ⟨⟨j, e⟩, hje⟩ := List.exists_mem_of_ne_nil _ hl
    exact ⟨m1, hm1, Or.inr ⟨j, e, hje⟩⟩
  · obtain ⟨⟨j, q⟩, hjq⟩ := List.exists_mem_of_ne_nil _ hl
    unfold effectiveEcdhInits ecdhInitsOf at hjq
    obtain ⟨⟨j', msg⟩, hmsg, hf'⟩ := List.mem_filterMap.mp hjq
    cases msg <;> simp at hf'
    obtain ⟨rfl, rfl⟩ := hf'
    obtain ⟨k, hk, hc⟩ := foreign_init_closes x hf hCc hSc hF hneg hG m1 j' hm1 _ hmsg (Or.inl ⟨_, rfl⟩)
    exact ⟨k, hm1.trans hk, Or.inl (Or.inr hc)⟩
  · obtain ⟨⟨j, r⟩, hjr⟩ := List.exists_mem_of_ne_nil _ hl
    unfold effectiveGexRequests gexRequestsOf at hjr
    obtain ⟨⟨j', msg⟩, hmsg, hf'⟩ := List.mem_filterMap.mp hjr
    cases msg <;> simp at hf'
    · obtain ⟨rfl, -⟩ := hf'
      obtain ⟨k, hk, hc⟩ := foreign_init_closes x hf hCc hSc hF hneg hG m1 j' hm1 _ hmsg
        (Or.inr (Or.inl ⟨_, rfl⟩))
      exact ⟨k, hm1.trans hk, Or.inl (Or.inr hc)⟩
    · obtain ⟨rfl, -⟩ := hf'
      obtain ⟨k, hk, hc⟩ := foreign_init_closes x hf hCc hSc hF hneg hG m1 j' hm1 _ hmsg
        (Or.inr (Or.inr ⟨_, _, _, rfl⟩))
      exact ⟨k, hm1.trans hk, Or.inl (Or.inr hc)⟩

/-! ## The server processes the KEXDH_INIT -/

theorem ownWindow_fst {t : Trace} {w : Nat × Nat} {a : Nat} (hw : ownWindow t 0 = some w)
    (ha : (sendPositions t isKexinitMsg)[0]? = some a) : w.1 = a := by
  unfold ownWindow at hw; rw [ha] at hw; simp at hw; rw [← hw]

theorem ownGuessWrong_eq {side : Side} {t : Trace} {ko kc ks : KexInit}
    (ho : ownKexinit t 0 = some ko) (hp : kexPairMsgs side t 0 = some (kc, ks)) :
    ownGuessWrong side t 0 = (ko.firstKexFollows && guessWrong rfcCaps kc ks) := by
  unfold ownGuessWrong; rw [ho, hp]

/-- The facts a sender's message in its first window gives the receiver:
what was sent before it holds no NEWKEYS and one KEXINIT. -/
theorem sent_in_window {T : Party} {side : Side} {E : Env} (b : Behaviour T) (hc : Conforms side E b)
    (m1 j : Nat) (msg : Msg) (hj : (b.tr m1)[j]? = some (.send msg)) (w : Nat × Nat)
    (hw : ownWindow (b.tr m1) 0 = some w) (hwj : w.1 < j) (hje : j < w.2) :
    ((sentMsgs ((b.tr m1).take j)).filter isNewkeysMsg).length = 0 ∧
      ((sentMsgs ((b.tr m1).take j)).filter isKexinitMsg).length = 1 ∧
      ∃ m1', m1 ≤ m1' ∧ ∃ c sb rb, c.side = side ∧ c.trace = b.tr m1' ∧ ConnOk E c sb rb := by
  obtain ⟨m1', hm1', c1, sb1, rb1, hside1, htr1, hok1⟩ := hc m1
  obtain ⟨-, hMay1, hKW1, -, -⟩ := connOk_parts hok1
  have pc := b.prefix_of_le hm1'
  obtain ⟨e', hw', hee⟩ := ownWindow_prefix pc (show ownWindow (b.tr m1) 0 = some (w.1, w.2) from hw)
  have h21 : ∀ (y : Nat) (m : Msg), (b.tr m1')[y]? = some (Ev.send m) → msgNum m = 21 →
      isNewkeysMsg m = true := fun y m hy h' => by
    have := hMay1 y m (by rw [htr1]; exact hy)
    exact newkeys_of_msgNum _ m this.2 h'
  obtain ⟨hn0, hk1⟩ := sender_window (b.tr m1') (htr1 ▸ hKW1) h21 w.1 e' hw' j hwj (by omega)
  rw [take_prefix_getElem? pc hj] at hn0 hk1
  exact ⟨hn0, hk1, m1', hm1', c1, sb1, rb1, hside1, htr1, hok1⟩

/-- A message a conforming party sent keeps the content rules (`MaySend`). -/
theorem sent_valid {T : Party} {side : Side} {E : Env} (b : Behaviour T) {m1 m1' : Nat} (hm : m1 ≤ m1')
    {c : Conn} {sb rb : Bytes} (hside : c.side = side) (htr : c.trace = b.tr m1') (hok : ConnOk E c sb rb)
    {j : Nat} {msg : Msg} (hj : (b.tr m1)[j]? = some (.send msg)) : MaySend side msg := by
  obtain ⟨-, hMay, -, -, -⟩ := connOk_parts hok
  have := hMay j msg (by rw [htr]; exact prefix_getElem? (b.prefix_of_le hm) hj)
  rw [hside] at this
  exact this.1

/-- RFC 4253 §8 step 2: the server processes the client's KEXDH_INIT, or a
party closes the connection. -/
theorem server_init {C S : Party} {PS : Prims} {AS : AuthPolicy} {EC ES : Env}
    (x : Exec C S) (hf : x.Fair) (hS : PartyLive .server PS AS S)
    (hCc : Conforms .client EC x.client) (hSc : Conforms .server ES x.server)
    {N : Nat} {kc ks : KexInit} {aC aS : Nat} (hF : Firsts x N kc ks aC aS)
    {n0 : Negotiated} {G : DhGroup} (hneg : negotiate rfcCaps kc ks = .ok n0) (hG : dhGroupOf n0.kex = some G)
    (m1 j : Nat) (hm1 : N ≤ m1) (e : Int) (hje : (j, e) ∈ effectiveInits .client (x.client.tr m1) 0) :
    ∃ m, m1 ≤ m ∧ ((¬ NoDisconnect (x.client.tr m) ∨ ¬ NoDisconnect (x.server.tr m)) ∨
      ∃ i s, (x.server.tr m)[i]? = some (.recv s (.kexdhInit e) .processed) ∧
        ((recvMsgs ((x.server.tr m).take i)).filter isNewkeysMsg).length = 0 ∧
        ((recvMsgs ((x.server.tr m).take i)).filter isKexinitMsg).length = 1 ∧
        recvMsgs ((x.server.tr m).take i) = sentMsgs ((x.client.tr m1).take j)) := by
  have hF1 := hF.later hm1
  have hmsg := (mem_effectiveInits _ _ _ _ _).mp hje
  obtain ⟨w, hw, hs, hgw⟩ := (mem_methodSentIn _ _ _ _ _).mp hmsg
  obtain ⟨hj, hwj, hjw⟩ := (mem_sentIn _ _ _ _).mp hs
  have hw1 : w.1 = aC := ownWindow_fst hw hF1.1
  obtain ⟨hn0, hk1, m1', hm1', c1, sb1, rb1, hside1, htr1, hok1⟩ :=
    sent_in_window x.client hCc m1 j _ hj w hw hwj hjw
  have hsv := (sent_valid x.client hm1' hside1 htr1 hok1 hj).2
  -- RFC 4253 §8: the client's e is in range
  have hdvok : dhValueOk G e = true := by
    obtain ⟨-, -, -, -, hk⟩ := connOk_parts hok1
    have hdh := (hk 0).2 kc ks n0 G (by rw [hside1, htr1]; exact (hF1.later hm1').pairC) hneg hG
    obtain ⟨x0, iC, iS, ow, pw, -, -, -, -, hmatch⟩ := hdh
    rw [hside1] at hmatch
    obtain ⟨-, hinits, -⟩ := hmatch
    have hin : (j, e) ∈ effectiveInits .client c1.trace 0 := by
      rw [htr1, mem_effectiveInits]
      exact methodSentIn_prefix (x.client.prefix_of_le hm1') _ (by rw [hF1.pairC]; rfl) hmsg
    exact (hinits j e hin).1.2.2.2
  obtain ⟨k, hk, hr⟩ := deliver_handle x.client x.server x.toServer hf.deliversToServer hS hf.serverActs hSc
    m1 j _ hj (Or.inl ⟨e, rfl⟩) (Or.inr rfl) hn0 hk1 hsv
    (fun k i s hh hk hi hv => by
      have hFk := hF1.later hk
      refine wrongGuess_false .server _ _ aC j i s _ hh hF1.1 hj (by omega) hv hi hk1 ?_
      intro sq kp c s' hp hc hfk hgw' hns
      obtain ⟨-, -, -, -, ⟨s1, hp1⟩, -⟩ := id hFk
      rw [hp1] at hp; simp at hp; obtain ⟨-, rfl⟩ := hp
      rw [hFk.pairS] at hc; simp at hc; obtain ⟨rfl, rfl⟩ := hc
      have hog : ownGuessWrong .client (x.client.tr m1) 0 = true := by
        rw [ownGuessWrong_eq (ownKexinit_of_first hF1.1 hF1.2.1) hF1.pairC, hfk, hgw']; rfl
      have := hgw hog
      rw [hw1, hns] at this
      exact this rfl)
    (fun k i s hh hk hi hv hbad => by
      obtain ⟨G', hG', hbad'⟩ := hbad
      obtain ⟨-, h0⟩ := recv_view _ i (by rw [hv]; exact hn0) (by rw [hv]; exact hk1)
      rw [recvGroupAt_dh (hF1.later hk).pairS hneg hG h0 G' hG', hdvok] at hbad'
      cases hbad')
  rcases hr with hc | ⟨i, s, hi, hv⟩ | ⟨hcl, -⟩
  · exact ⟨k, hk, Or.inl (Or.inr hc)⟩
  · exact ⟨k, hk, Or.inr ⟨i, s, hi, by rw [hv]; exact hn0, by rw [hv]; exact hk1, hv⟩⟩
  · cases hcl

/-! ## The server's KEXDH_REPLY and NEWKEYS -/

theorem mem_processedEcdhInitsIn {t : Trace} {w : Nat × Nat} {i : Nat} {q : Bytes}
    (h : (i, q) ∈ processedEcdhInitsIn t w) : ∃ s, t[i]? = some (.recv s (.kexEcdhInit q) .processed) := by
  unfold processedEcdhInitsIn at h
  obtain ⟨⟨i', ev⟩, hm, hf⟩ := List.mem_filterMap.mp h
  rw [mem_indexed_iff] at hm
  rcases ev with _ | ⟨s0, m0, h0⟩ | _ <;> try (simp at hf; done)
  rcases h0 with _ | _ | _ <;> try (simp at hf; done)
  cases m0 <;> try (simp at hf; done)
  simp only [Option.ite_none_right_eq_some, Option.some.injEq, Prod.mk.injEq] at hf
  obtain ⟨-, rfl, rfl⟩ := hf
  exact ⟨s0, hm⟩

theorem mem_processedGexInitsIn {t : Trace} {w : Nat × Nat} {i : Nat} {e : Int}
    (h : (i, e) ∈ processedGexInitsIn t w) : ∃ s, t[i]? = some (.recv s (.kexGexInit e) .processed) := by
  unfold processedGexInitsIn at h
  obtain ⟨⟨i', ev⟩, hm, hf⟩ := List.mem_filterMap.mp h
  rw [mem_indexed_iff] at hm
  rcases ev with _ | ⟨s0, m0, h0⟩ | _ <;> try (simp at hf; done)
  rcases h0 with _ | _ | _ <;> try (simp at hf; done)
  cases m0 <;> try (simp at hf; done)
  simp only [Option.ite_none_right_eq_some, Option.some.injEq, Prod.mk.injEq] at hf
  obtain ⟨-, rfl, rfl⟩ := hf
  exact ⟨s0, hm⟩

/-- The receive at i, after one KEXINIT and no NEWKEYS received, as the
receiver's trace grows: still there, with the same messages before it. -/
theorem recv_later {T : Party} (b : Behaviour T) {n m i s : Nat} {msg : Msg} {hh : Handling} (hnm : n ≤ m)
    (hi : (b.tr n)[i]? = some (.recv s msg hh)) :
    (b.tr m)[i]? = some (.recv s msg hh) ∧ recvMsgs ((b.tr m).take i) = recvMsgs ((b.tr n).take i) := by
  have hp := b.prefix_of_le hnm
  exact ⟨prefix_getElem? hp hi, by rw [take_prefix_getElem? hp hi]⟩

/-- RFC 4253 §8 step 2: the server that processed the KEXDH_INIT sends its
KEXDH_REPLY in the first exchange, or closes the connection. -/
theorem server_reply {S : Party} {PS : Prims} {AS : AuthPolicy} (b : Behaviour S)
    (hS : PartyLive .server PS AS S) (fair : b.Acts) (m2 i s : Nat) (e : Int)
    (hi : (b.tr m2)[i]? = some (.recv s (.kexdhInit e) .processed))
    (hn0 : ((recvMsgs ((b.tr m2).take i)).filter isNewkeysMsg).length = 0)
    (hk1 : ((recvMsgs ((b.tr m2).take i)).filter isKexinitMsg).length = 1) :
    ∃ m3, m2 ≤ m3 ∧ (¬ NoDisconnect (b.tr m3) ∨
      ∃ jr kS f g, (jr, kS, f, g) ∈ sentRepliesIn .server (b.tr m3) 0) := by
  have hO : Obliged S (dhReplyObligation .server) := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, hO, -, -, -, -, -, -, -, -, -, -⟩ := hS; exact hO
  have hstay : ∀ m, m2 ≤ m → (dhReplyObligation .server).owed (b.tr m) i := by
    intro m hm
    obtain ⟨hi', hv'⟩ := recv_later b hm hi
    obtain ⟨p0, b0, hw, hp0, hb0⟩ := peer_window_covers (b.tr m) i s _ _ hi' rfl
      (by rw [hv']; exact hn0) (by rw [hv']; omega)
    exact ⟨rfl, 0, (p0, b0), hw, Or.inl ⟨e, (mem_processedInitsIn _ _ _ _).mpr ⟨⟨s, hi'⟩, hp0, hb0⟩⟩⟩
  obtain ⟨m3, hm3, hr⟩ := discharged_along b _ hO fair m2 i hstay
  refine ⟨m3, hm3, ?_⟩
  rcases hr with ⟨k, w, ow, hw, -, h⟩ | hc
  swap
  · exact Or.inl hc
  obtain ⟨hi3, hv3⟩ := recv_later b hm3 hi
  rcases h with ⟨⟨e', he'⟩, hne⟩ | ⟨⟨q, hq⟩, -⟩ | ⟨⟨e', he'⟩, -⟩
  · obtain ⟨-, hwi, -⟩ := (mem_processedInitsIn _ _ _ _).mp he'
    have hk0 := peer_window_index (b.tr m3) k w.1 w.2 i hw hwi (by rw [hv3]; omega)
    subst hk0
    obtain ⟨⟨jr, kS, f, g⟩, hr⟩ := List.exists_mem_of_ne_nil _ hne
    exact Or.inr ⟨jr, kS, f, g, hr⟩
  · obtain ⟨s', hs'⟩ := mem_processedEcdhInitsIn hq
    rw [hi3] at hs'; simp at hs'
  · obtain ⟨s', hs'⟩ := mem_processedGexInitsIn he'
    rw [hi3] at hs'; simp at hs'

/-- RFC 4253 §7.3: a party that has done its part of DH exchange 0 sends
NEWKEYS, or closes the connection. -/
theorem sends_newkeys {T : Party} {side : Side} {P : Prims} {A : AuthPolicy} (b : Behaviour T)
    (hT : PartyLive side P A T) (fair : b.Acts) (n i : Nat)
    (hdone : ∀ m, n ≤ m → dhDoneAt side (b.tr m) i 0) :
    ∃ m, n ≤ m ∧ (¬ NoDisconnect (b.tr m) ∨ ∃ jn, (sendPositions (b.tr m) isNewkeysMsg)[0]? = some jn) := by
  have hO : Obliged T (newkeysObligation side) := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hO, -, -, -, -, -, -, -, -, -⟩ := hT; exact hO
  obtain ⟨m, hm, hr⟩ := discharged_along b _ hO fair n i (fun m hm => ⟨0, hdone m hm⟩)
  refine ⟨m, hm, ?_⟩
  rcases hr with hmet | hc
  · have := hmet 0 (hdone m hm)
    exact Or.inr ⟨_, List.getElem?_eq_getElem this⟩
  · exact Or.inl hc

theorem server_newkeys {C S : Party} {PS : Prims} {AS : AuthPolicy} (x : Exec C S)
    (hS : PartyLive .server PS AS S) (fair : x.server.Acts)
    {N : Nat} {kc ks : KexInit} {aC aS : Nat} (hF : Firsts x N kc ks aC aS)
    (m3 jr : Nat) (hm3 : N ≤ m3) (kS : Bytes) (f : Int) (g : Bytes)
    (hr : (jr, kS, f, g) ∈ sentRepliesIn .server (x.server.tr m3) 0) :
    ∃ m, m3 ≤ m ∧ (¬ NoDisconnect (x.server.tr m) ∨
      ∃ jn, (sendPositions (x.server.tr m) isNewkeysMsg)[0]? = some jn) := by
  refine sends_newkeys x.server hS fair m3 jr (fun m hm => ?_)
  have hmem := methodSentIn_prefix (x.server.prefix_of_le hm) .server
    (by rw [(hF.later hm3).pairS]; rfl) ((mem_sentRepliesIn _ _ _ _ _ _ _).mp hr)
  obtain ⟨w, hw, -, -⟩ := (mem_methodSentIn _ _ _ _ _).mp hmem
  exact ⟨w, hw, Or.inl ⟨(jr, kS, f, g), (mem_sentRepliesIn _ _ _ _ _ _ _).mpr hmem, rfl⟩⟩

/-! ## The client processes the KEXDH_REPLY -/

/-- RFC 4253 §8 step 3: the client processes the server's KEXDH_REPLY, or
refuses it because it does not accept K_S or the signature, or a party
closes the connection. -/
theorem client_reply {C S : Party} {PC : Prims} {AC : AuthPolicy} {EC ES : Env}
    (x : Exec C S) (hf : x.Fair) (hC : PartyLive .client PC AC C)
    (hCc : Conforms .client EC x.client) (hSc : Conforms .server ES x.server)
    {N : Nat} {kc ks : KexInit} {aC aS : Nat} (hF : Firsts x N kc ks aC aS)
    {n0 : Negotiated} {G : DhGroup} (hneg : negotiate rfcCaps kc ks = .ok n0) (hG : dhGroupOf n0.kex = some G)
    (m3 jr : Nat) (hm3 : N ≤ m3) (kS : Bytes) (f : Int) (g : Bytes)
    (hr : (jr, kS, f, g) ∈ sentRepliesIn .server (x.server.tr m3) 0) :
    ∃ m, m3 ≤ m ∧ ((¬ NoDisconnect (x.client.tr m) ∨ ¬ NoDisconnect (x.server.tr m)) ∨
      (∃ i s, (x.client.tr m)[i]? = some (.recv s (.kexdhReply kS f g) (.refused .kexFailed)) ∧
        recvMsgs ((x.client.tr m).take i) = sentMsgs ((x.server.tr m3).take jr)) ∨
      ∃ i s, (x.client.tr m)[i]? = some (.recv s (.kexdhReply kS f g) .processed) ∧
        ((recvMsgs ((x.client.tr m).take i)).filter isNewkeysMsg).length = 0 ∧
        ((recvMsgs ((x.client.tr m).take i)).filter isKexinitMsg).length = 1) := by
  have hF3 := hF.later hm3
  have hmsg := (mem_sentRepliesIn _ _ _ _ _ _ _).mp hr
  obtain ⟨w, hw, hs, hgw⟩ := (mem_methodSentIn _ _ _ _ _).mp hmsg
  obtain ⟨hj, hwj, hjw⟩ := (mem_sentIn _ _ _ _).mp hs
  have hw1 : w.1 = aS := ownWindow_fst hw hF3.2.2.1
  obtain ⟨hn0, hk1, m3', hm3', c3, sb3, rb3, hside3, htr3, hok3⟩ :=
    sent_in_window x.server hSc m3 jr _ hj w hw hwj hjw
  have hsv := (sent_valid x.server hm3' hside3 htr3 hok3 hj).2
  -- RFC 4253 §8: the server's f is in range
  have hdvok : dhValueOk G f = true := by
    obtain ⟨-, -, -, -, hk⟩ := connOk_parts hok3
    have hdh := (hk 0).2 kc ks n0 G (by rw [hside3, htr3]; exact (hF3.later hm3').pairS) hneg hG
    obtain ⟨y, iC, iS, ow, pw, -, -, -, -, hmatch⟩ := hdh
    rw [hside3] at hmatch
    obtain ⟨-, -, -, hrep, -⟩ := hmatch
    have hin : (jr, kS, f, g) ∈ sentRepliesIn .server c3.trace 0 := by
      rw [htr3, mem_sentRepliesIn]
      exact methodSentIn_prefix (x.server.prefix_of_le hm3') _ (by rw [hF3.pairS]; rfl) hmsg
    obtain ⟨i0, e0, kS0, hi0, hlt, hhk, hrok⟩ := hrep jr kS f g hin
    obtain ⟨-, -, K, hsdh, -⟩ := hrok
    exact hsdh.2.2.2.2.1
  obtain ⟨k, hk, hres⟩ := deliver_handle x.server x.client x.toClient hf.deliversToClient hC hf.clientActs hCc
    m3 jr _ hj (Or.inr (Or.inl ⟨kS, f, g, rfl⟩)) (Or.inr rfl) hn0 hk1 hsv
    (fun k i s hh hk hi hv => by
      have hFk := hF3.later hk
      refine wrongGuess_false .client _ _ aS jr i s _ hh hF3.2.2.1 hj (by omega) hv hi hk1 ?_
      intro sq kp c s' hp hc hfk hgw' hns
      obtain ⟨-, -, -, -, -, ⟨s2, hp2⟩⟩ := id hFk
      rw [hp2] at hp; simp at hp; obtain ⟨-, rfl⟩ := hp
      rw [hFk.pairC] at hc; simp at hc; obtain ⟨rfl, rfl⟩ := hc
      have hog : ownGuessWrong .server (x.server.tr m3) 0 = true := by
        rw [ownGuessWrong_eq (ownKexinit_of_first hF3.2.2.1 hF3.2.2.2.1) hF3.pairS, hfk, hgw']; rfl
      have := hgw hog
      rw [hw1, hns] at this
      exact this rfl)
    (fun k i s hh hk hi hv hbad => by
      obtain ⟨G', hG', hbad'⟩ := hbad
      obtain ⟨-, h0⟩ := recv_view _ i (by rw [hv]; exact hn0) (by rw [hv]; exact hk1)
      rw [recvGroupAt_dh (hF3.later hk).pairC hneg hG h0 G' hG', hdvok] at hbad'
      cases hbad')
  refine ⟨k, hk, ?_⟩
  rcases hres with hc | ⟨i, s, hi, hv⟩ | ⟨-, ⟨i, s, hi, hv⟩, -⟩
  · exact Or.inl (Or.inl hc)
  · exact Or.inr (Or.inr ⟨i, s, hi, by rw [hv]; exact hn0, by rw [hv]; exact hk1⟩)
  · exact Or.inr (Or.inl ⟨i, s, hi, hv⟩)

/-- RFC 4253 §7.3: the client that processed the KEXDH_REPLY sends NEWKEYS,
or closes the connection. -/
theorem client_newkeys {C : Party} {PC : Prims} {AC : AuthPolicy} (b : Behaviour C)
    (hC : PartyLive .client PC AC C) (fair : b.Acts) (m5 i s : Nat) (kS : Bytes) (f : Int) (g : Bytes)
    (hi : (b.tr m5)[i]? = some (.recv s (.kexdhReply kS f g) .processed))
    (hn0 : ((recvMsgs ((b.tr m5).take i)).filter isNewkeysMsg).length = 0)
    (hk1 : ((recvMsgs ((b.tr m5).take i)).filter isKexinitMsg).length = 1) :
    ∃ m, m5 ≤ m ∧ (¬ NoDisconnect (b.tr m) ∨ ∃ jn, (sendPositions (b.tr m) isNewkeysMsg)[0]? = some jn) := by
  refine sends_newkeys b hC fair m5 i (fun m hm => ?_)
  obtain ⟨hi', hv'⟩ := recv_later b hm hi
  obtain ⟨p0, b0, hw, hp0, hb0⟩ := peer_window_covers (b.tr m) i s _ _ hi' rfl
    (by rw [hv']; exact hn0) (by rw [hv']; omega)
  exact ⟨(p0, b0), hw, Or.inl ⟨(i, kS, f, g),
    (mem_processedRepliesIn _ _ _ _ _ _).mpr ⟨⟨s, hi'⟩, hp0, hb0⟩, rfl⟩⟩

/-! ## NEWKEYS crosses -/

theorem not_guess_newkeys (side : Side) (pref : Option Bytes) : ¬ GuessPacketOk side pref .newkeys := by
  unfold GuessPacketOk
  split
  · rintro ⟨-, x, e, h, -⟩; cases h
  · rintro ⟨-, q, h⟩; cases h
  · split
    · rintro ⟨-, ⟨n, h⟩ | ⟨a, n, b, h⟩⟩ <;> cases h
    · simp [msgNum_newkeys, isKexMethodSpecific]

/-- A conforming sender's first NEWKEYS: what it sent before holds no NEWKEYS
and one KEXINIT. -/
theorem first_newkeys {T : Party} {side : Side} {E : Env} (b : Behaviour T) (hc : Conforms side E b)
    (m jn : Nat) (hjn : (sendPositions (b.tr m) isNewkeysMsg)[0]? = some jn) :
    (b.tr m)[jn]? = some (.send .newkeys) ∧
      ((sentMsgs ((b.tr m).take jn)).filter isNewkeysMsg).length = 0 ∧
      ((sentMsgs ((b.tr m).take jn)).filter isKexinitMsg).length = 1 ∧
      ∃ m', m ≤ m' ∧ ∃ c sb rb, c.side = side ∧ c.trace = b.tr m' ∧ ConnOk E c sb rb := by
  obtain ⟨⟨mn, hmn, hkn⟩, hc0⟩ := (sendPositions_get _ _ 0 jn).mp hjn
  have hmn' : mn = .newkeys := by cases mn <;> first | rfl | cases hkn
  subst hmn'
  obtain ⟨m', hm', c, sb, rb, hside, htr, hok⟩ := hc m
  obtain ⟨-, hMay, hKW, -, -⟩ := connOk_parts hok
  have hp := b.prefix_of_le hm'
  have hj' : (b.tr m')[jn]? = some (.send .newkeys) := prefix_getElem? hp hmn
  have htake := take_prefix_getElem? hp hmn
  obtain ⟨R, hsplit⟩ : ∃ R, sentMsgs (b.tr m') = sentMsgs ((b.tr m').take jn) ++ .newkeys :: R := by
    obtain ⟨A, B, hAB, hA⟩ := split_at hj'
    refine ⟨sentMsgs B, ?_⟩
    rw [hAB, List.take_left' hA, sentMsgs_append, sentMsgs_send]
  have hKW' : kexWindowOk false (sentMsgs ((b.tr m').take jn) ++ .newkeys :: R) = true := by
    rw [← hsplit, ← htr]; exact hKW
  have hmem : ∀ x ∈ sentMsgs ((b.tr m').take jn), ∃ y : Nat, (b.tr m')[y]? = some (Ev.send x) := by
    intro x hx
    obtain ⟨y, hy⟩ := List.mem_iff_getElem?.mp (mem_sentMsgs.mp hx)
    exact ⟨y, prefix_getElem? (List.take_prefix _ _) hy⟩
  have h20 : ∀ x ∈ sentMsgs ((b.tr m').take jn), msgNum x = 20 → isKexinitMsg x = true := by
    intro x hx h'
    obtain ⟨y, hy⟩ := hmem x hx
    exact kexinit_of_msgNum _ x (hMay y x (by rw [htr]; exact hy)).2 h'
  have h21 : ∀ x ∈ sentMsgs ((b.tr m').take jn), msgNum x = 21 → isNewkeysMsg x = true := by
    intro x hx h'
    obtain ⟨y, hy⟩ := hmem x hx
    exact newkeys_of_msgNum _ x (hMay y x (by rw [htr]; exact hy)).2 h'
  have hge := kexinit_before_newkeys _ _ hKW' h20
  have hle := kexinit_count false _ (kexWindowOk_append_left _ _ _ hKW')
    (filter_length_eq_zero (by rw [htake]; exact hc0)) h21
  rw [htake] at hge hle
  exact ⟨hmn, hc0, by simp at hle; omega, m', hm', c, sb, rb, hside, htr, hok⟩

/-- A NEWKEYS a conforming party sent as its first reaches a conforming peer,
which processes it, or a party closes the connection. -/
theorem newkeys_crosses {TA TB : Party} {sideA sideB : Side} {PB : Prims} {AB : AuthPolicy} {EA EB : Env}
    (a : Behaviour TA) (b : Behaviour TB) (hs : Stream a b) (hd : Delivers a b)
    (hB : PartyLive sideB PB AB TB) (fairB : b.Acts) (hAc : Conforms sideA EA a) (hBc : Conforms sideB EB b)
    (n0 : Nat) (aA : Nat) (kA : KexInit) (haA : (sendPositions (a.tr n0) isKexinitMsg)[0]? = some aA)
    (hkA : (a.tr n0)[aA]? = some (.send (.kexinit kA)))
    (hpeer : ∀ k, n0 ≤ k → ∃ s kB, peerKexinit (b.tr k) 0 = some (s, kA) ∧
      kexPairMsgs sideB (b.tr k) 0 = some kB ∧ kexPairMsgs sideA (a.tr n0) 0 = some kB)
    (m jn : Nat) (hm : n0 ≤ m) (hjn : (sendPositions (a.tr m) isNewkeysMsg)[0]? = some jn) :
    ∃ k, m ≤ k ∧ (¬ NoDisconnect (b.tr k) ∨
      ∃ (i s : Nat), (b.tr k)[i]? = some (Ev.recv s .newkeys .processed)) := by
  obtain ⟨hj, hn0, hk1, m', hm', c, sb, rb, hside, htr, hok⟩ := first_newkeys a hAc m jn hjn
  have hsv := (sent_valid a hm' hside htr hok hj).2
  have haA' := sendPositions_get_prefix (a.prefix_of_le hm) _ haA
  have haj : aA < jn := by
    obtain ⟨-, hc0⟩ := (sendPositions_get _ _ 0 aA).mp haA'
    rcases Nat.lt_or_ge aA jn with h | h
    · exact h
    · have := sent_count_mono_p (a.tr m) isKexinitMsg h; omega
  obtain ⟨k, hk, hres⟩ := deliver_handle a b hs hd hB fairB hBc m jn _ hj (Or.inr (Or.inr rfl)) (Or.inl rfl)
    hn0 hk1 hsv
    (fun k i s hh hk hi hv => by
      refine wrongGuess_false sideB _ _ aA jn i s _ hh haA' hj haj hv hi hk1 ?_
      intro sq kp c' s' hp hc' hfk hgw' hns
      obtain ⟨s1, kB, hp1, hcB, hcA⟩ := hpeer k (by omega)
      rw [hp1] at hp; simp at hp; obtain ⟨-, rfl⟩ := hp
      -- RFC 4253 §7.1: the packet after a KEXINIT with first_kex_packet_follows is DISCONNECT or a guess
      obtain ⟨-, -, -, -, hk⟩ := connOk_parts hok
      have hog := (hk 0).1
      have hpm := a.prefix_of_le hm
      have hpm' := a.prefix_of_le hm'
      obtain ⟨w, hw⟩ : ∃ w, ownWindow c.trace 0 = some w := by
        unfold ownWindow; rw [htr, sendPositions_get_prefix hpm' _ haA']; exact ⟨_, rfl⟩
      have hw1 : w.1 = aA := by
        rw [htr] at hw; exact ownWindow_fst hw (sendPositions_get_prefix hpm' _ haA')
      have hown : ownKexinit c.trace 0 = some kA := by
        rw [htr]; exact ownKexinit_of_first (sendPositions_get_prefix (hpm.trans hpm') _ haA)
          (prefix_getElem? (hpm.trans hpm') hkA)
      have hguess := hog w kA hw hown
      rw [hfk] at hguess
      simp only [↓reduceIte] at hguess
      have hns' : nextSend c.trace w.1 = some (jn, .newkeys) := by
        rw [hw1, htr]; exact nextSend_prefix hpm' hns
      rcases hguess jn .newkeys hns' with h | h
      · cases h
      · rw [hside] at h; exact not_guess_newkeys _ _ h)
    (fun _ _ _ _ _ _ _ h => h)
  refine ⟨k, hk, ?_⟩
  rcases hres with hc | ⟨i, s, hi, -⟩ | ⟨-, -, k', f', g', h⟩
  · exact Or.inl hc
  · exact Or.inr ⟨i, s, hi⟩
  · cases h

/-! ## The key exchange completes -/

theorem send_of_first {t : Trace} {jn : Nat} (h : (sendPositions t isNewkeysMsg)[0]? = some jn) :
    Ev.send .newkeys ∈ t := by
  obtain ⟨⟨mn, hmn, hkn⟩, -⟩ := (sendPositions_get _ _ 0 jn).mp h
  have : mn = .newkeys := by cases mn <;> first | rfl | cases hkn
  subst this
  exact List.mem_of_getElem? hmn

/-- The client refused, as a failed key exchange (RFC 4253 §8 step 3), the
KEXDH_REPLY the server sent in the first exchange, in answer to the
KEXDH_INIT the client sent there: the two first KEXINITs `kc` and `ks` (with
DH group `G` negotiated), the client's KEXDH_INIT `e` at position `j`, the
server's processing of it at `i2`, the server's KEXDH_REPLY at `jr`, and the
client's refusal of it at `i`, each with what the receiver had received
before it. -/
def FirstReplyRefused {C S : Party} (x : Exec C S) (m : Nat) : Prop :=
  ∃ N kc ks aC aS n0 G m1 j e m2 i2 s2 m3 jr kS f g i s,
    Firsts x N kc ks aC aS ∧ negotiate rfcCaps kc ks = .ok n0 ∧ dhGroupOf n0.kex = some G ∧
    N ≤ m1 ∧ (j, e) ∈ effectiveInits .client (x.client.tr m1) 0 ∧
    m1 ≤ m2 ∧ (x.server.tr m2)[i2]? = some (.recv s2 (.kexdhInit e) .processed) ∧
    ((recvMsgs ((x.server.tr m2).take i2)).filter isNewkeysMsg).length = 0 ∧
    ((recvMsgs ((x.server.tr m2).take i2)).filter isKexinitMsg).length = 1 ∧
    recvMsgs ((x.server.tr m2).take i2) = sentMsgs ((x.client.tr m1).take j) ∧
    m2 ≤ m3 ∧ (jr, kS, f, g) ∈ sentRepliesIn .server (x.server.tr m3) 0 ∧
    m3 ≤ m ∧ (x.client.tr m)[i]? = some (.recv s (.kexdhReply kS f g) (.refused .kexFailed)) ∧
    recvMsgs ((x.client.tr m).take i) = sentMsgs ((x.server.tr m3).take jr)

/-- `dh_kex_completes`, with the client's refusal stated in full
(`FirstReplyRefused`). -/
theorem dh_kex_core {C S : Party} {PC PS : Prims} {AC AS : AuthPolicy} {EC ES : Env}
    (x : Exec C S) (hf : x.Fair) (hC : PartyLive .client PC AC C) (hS : PartyLive .server PS AS S)
    (hCc : Conforms .client EC x.client) (hSc : Conforms .server ES x.server) :
    ∃ m,
      (Ev.send .newkeys ∈ x.client.tr m ∧ Ev.send .newkeys ∈ x.server.tr m ∧
        (∃ s, Ev.recv s .newkeys .processed ∈ x.client.tr m) ∧
        (∃ s, Ev.recv s .newkeys .processed ∈ x.server.tr m)) ∨
      ¬ NoDisconnect (x.client.tr m) ∨ ¬ NoDisconnect (x.server.tr m) ∨
      FirstReplyRefused x m ∨
      (∃ kc ks, ownKexinit (x.client.tr m) 0 = some kc ∧ ownKexinit (x.server.tr m) 0 = some ks ∧
        ∀ n, negotiate rfcCaps kc ks = .ok n → dhGroupOf n.kex = none) := by
  obtain ⟨N, hN⟩ := firsts x hf hC hS
  rcases hN with (hc | hc) | ⟨kc, ks, aC, aS, hF⟩
  · exact ⟨N, Or.inr (Or.inl hc)⟩
  · exact ⟨N, Or.inr (Or.inr (Or.inl hc))⟩
  by_cases hdh : ∃ n0 G, negotiate rfcCaps kc ks = .ok n0 ∧ dhGroupOf n0.kex = some G
  swap
  · refine ⟨N, Or.inr (Or.inr (Or.inr (Or.inr ⟨kc, ks, ownKexinit_of_first hF.1 hF.2.1,
      ownKexinit_of_first hF.2.2.1 hF.2.2.2.1, fun n hn => ?_⟩)))⟩
    cases hg : dhGroupOf n.kex with
    | none => rfl
    | some G => exact absurd ⟨n, G, hn, hg⟩ hdh
  obtain ⟨n0, G, hneg, hG⟩ := hdh
  -- RFC 4253 §8 step 1: the client's KEXDH_INIT
  obtain ⟨m1, hm1, h1⟩ := client_init x hf hC hCc hSc hF hneg hG
  rcases h1 with (hc | hc) | ⟨j, e, hje⟩
  · exact ⟨m1, Or.inr (Or.inl hc)⟩
  · exact ⟨m1, Or.inr (Or.inr (Or.inl hc))⟩
  -- step 2: the server processes it and answers
  obtain ⟨m2, hm2, h2⟩ := server_init x hf hS hCc hSc hF hneg hG m1 j hm1 e hje
  rcases h2 with (hc | hc) | ⟨i, s, hi, hn0, hk1, hv2⟩
  · exact ⟨m2, Or.inr (Or.inl hc)⟩
  · exact ⟨m2, Or.inr (Or.inr (Or.inl hc))⟩
  obtain ⟨m3, hm3, h3⟩ := server_reply x.server hS hf.serverActs m2 i s e hi hn0 hk1
  rcases h3 with hc | ⟨jr, kS, f, g, hr⟩
  · exact ⟨m3, Or.inr (Or.inr (Or.inl hc))⟩
  have hN3 : N ≤ m3 := by omega
  -- §7.3: the server's NEWKEYS
  obtain ⟨m4, hm4, h4⟩ := server_newkeys x hS hf.serverActs hF m3 jr hN3 kS f g hr
  rcases h4 with hc | ⟨jn, hjn⟩
  · exact ⟨m4, Or.inr (Or.inr (Or.inl hc))⟩
  -- step 3: the client processes the reply
  obtain ⟨m5, hm5, h5⟩ := client_reply x hf hC hCc hSc hF hneg hG m3 jr hN3 kS f g hr
  rcases h5 with (hc | hc) | ⟨i', s', hi', hv'⟩ | ⟨i', s', hi', hn0', hk1'⟩
  · exact ⟨m5, Or.inr (Or.inl hc)⟩
  · exact ⟨m5, Or.inr (Or.inr (Or.inl hc))⟩
  · exact ⟨m5, Or.inr (Or.inr (Or.inr (Or.inl ⟨N, kc, ks, aC, aS, n0, G, m1, j, e, m2, i, s, m3, jr, kS, f,
      g, i', s', hF, hneg, hG, hm1, hje, hm2, hi, hn0, hk1, hv2, hm3, hr, hm5, hi', hv'⟩)))⟩
  -- §7.3: the client's NEWKEYS
  obtain ⟨m6, hm6, h6⟩ := client_newkeys x.client hC hf.clientActs m5 i' s' kS f g hi' hn0' hk1'
  rcases h6 with hc | ⟨jc, hjc⟩
  · exact ⟨m6, Or.inr (Or.inl hc)⟩
  -- each NEWKEYS reaches the other side, which processes it
  obtain ⟨m7, hm7, h7⟩ := newkeys_crosses x.client x.server x.toServer hf.deliversToServer hS hf.serverActs
    hCc hSc N aC kc hF.1 hF.2.1
    (fun k hk => by
      obtain ⟨-, -, -, -, ⟨s1, hp1⟩, -⟩ := hF.later hk
      exact ⟨s1, (kc, ks), hp1, (hF.later hk).pairS, hF.pairC⟩)
    m6 jc (by omega) hjc
  rcases h7 with hc | ⟨i7, s7, hi7⟩
  · exact ⟨m7, Or.inr (Or.inr (Or.inl hc))⟩
  obtain ⟨m8, hm8, h8⟩ := newkeys_crosses x.server x.client x.toClient hf.deliversToClient hC hf.clientActs
    hSc hCc N aS ks hF.2.2.1 hF.2.2.2.1
    (fun k hk => by
      obtain ⟨-, -, -, -, -, ⟨s2, hp2⟩⟩ := hF.later hk
      exact ⟨s2, (kc, ks), hp2, (hF.later hk).pairC, hF.pairS⟩)
    m4 jn (by omega) hjn
  rcases h8 with hc | ⟨i8, s8, hi8⟩
  · exact ⟨m8, Or.inr (Or.inl hc)⟩
  -- all four, at the latest of these moments
  let M := max (max m4 m6) (max m7 m8)
  refine ⟨M, Or.inl ⟨?_, ?_, ⟨s8, ?_⟩, ⟨s7, ?_⟩⟩⟩
  · exact (x.client.prefix_of_le (show m6 ≤ M by omega)).subset (send_of_first hjc)
  · exact (x.server.prefix_of_le (show m4 ≤ M by omega)).subset (send_of_first hjn)
  · exact (x.client.prefix_of_le (show m8 ≤ M by omega)).subset (List.mem_of_getElem? hi8)
  · exact (x.server.prefix_of_le (show m7 ≤ M by omega)).subset (List.mem_of_getElem? hi7)

/-- RFC 4253 §7.3, "Key exchange ends by each side sending an
SSH_MSG_NEWKEYS message", for the first key exchange of a conforming client
and a conforming server over one connection under the RFCs' fairness: after
a finite time each side has sent NEWKEYS and processed the other side's
NEWKEYS; or a party has closed the connection (RFC 4253 §11.1); or the
client did not accept the server's host key or signature and refused the
KEXDH_REPLY (RFC 4253 §8 step 3: "C verifies that K_S really is the host key
for S"); or the first exchange negotiated no Diffie-Hellman group method of
RFC 4253 §8 (this theorem covers those methods). -/
theorem dh_kex_completes {C S : Party} {PC PS : Prims} {AC AS : AuthPolicy} {EC ES : Env}
    (x : Exec C S) (hf : x.Fair) (hC : PartyLive .client PC AC C) (hS : PartyLive .server PS AS S)
    (hCc : Conforms .client EC x.client) (hSc : Conforms .server ES x.server) :
    ∃ m,
      (Ev.send .newkeys ∈ x.client.tr m ∧ Ev.send .newkeys ∈ x.server.tr m ∧
        (∃ s, Ev.recv s .newkeys .processed ∈ x.client.tr m) ∧
        (∃ s, Ev.recv s .newkeys .processed ∈ x.server.tr m)) ∨
      ¬ NoDisconnect (x.client.tr m) ∨ ¬ NoDisconnect (x.server.tr m) ∨
      (∃ s k f g, Ev.recv s (.kexdhReply k f g) (.refused .kexFailed) ∈ x.client.tr m) ∨
      (∃ kc ks, ownKexinit (x.client.tr m) 0 = some kc ∧ ownKexinit (x.server.tr m) 0 = some ks ∧
        ∀ n, negotiate rfcCaps kc ks = .ok n → dhGroupOf n.kex = none) := by
  obtain ⟨m, h⟩ := dh_kex_core x hf hC hS hCc hSc
  refine ⟨m, ?_⟩
  rcases h with h | h | h | ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, kS, f, g, i, s, -, -, -, -, -, -, -, -, -, -,
      -, -, -, hi, -⟩ | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨s, kS, f, g, List.mem_of_getElem? hi⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr h)))

/-! ## The premise can hold: the witness session -/

namespace Witness

open Ssh.Witness Ssh.WitnessServer Ssh.Liveness.Witness

theorem client_conforms (P : Prims) (sign : Bytes → Bytes) (A : AuthPolicy) (h : PrimsOk P sign) :
    Conforms .client (envC P A) (Liveness.Witness.client P sign) := fun n =>
  ⟨max n 34, Nat.le_max_left _ _, conn P sign, sentBytes P, readBytes P sign, rfl,
    (client_full P sign (Nat.le_max_right _ _)).symm, client_connOk P sign A h⟩

theorem server_conforms (P : Prims) (sign : Bytes → Bytes) (h : PrimsOk P sign) :
    Conforms .server (envS P) (Liveness.Witness.server P sign) := fun n =>
  ⟨max n 34, Nat.le_max_left _ _, sconn P sign, readBytes P sign, sentBytes P, rfl,
    (server_full P sign (Nat.le_max_right _ _)).symm, server_connOk P sign h⟩

/-- The premise of `dh_kex_completes` can hold: the witness client and server
meet `PartyLive`, run the whole session as a fair execution, and their
connections meet `ConnOk`. -/
theorem premise_holds :
    PartyLive .client witnessPrims policy (clientParty witnessPrims witnessSign) ∧
    PartyLive .server witnessPrims policy (serverParty witnessPrims witnessSign) ∧
    (exec witnessPrims witnessSign).Fair ∧
    Conforms .client (envC witnessPrims policy) (exec witnessPrims witnessSign).client ∧
    Conforms .server (envS witnessPrims) (exec witnessPrims witnessSign).server :=
  ⟨(fair_exec witnessPrims witnessSign).1, (fair_exec witnessPrims witnessSign).2.1,
    (fair_exec witnessPrims witnessSign).2.2,
    client_conforms witnessPrims witnessSign policy witnessPrims_ok,
    server_conforms witnessPrims witnessSign witnessPrims_ok⟩

/-- In that execution the key exchange completes while the connection is
open: the conclusion of `dh_kex_completes` holds by its first case, not by a
close, a refusal or another method. After twelve steps each side has sent
NEWKEYS and processed the other's. -/
theorem completes_open (P : Prims) (sign : Bytes → Bytes) :
    (Ev.send .newkeys ∈ (exec P sign).client.tr 12 ∧ Ev.send .newkeys ∈ (exec P sign).server.tr 12 ∧
      Ev.recv 2 .newkeys .processed ∈ (exec P sign).client.tr 12 ∧
      Ev.recv 2 .newkeys .processed ∈ (exec P sign).server.tr 12) ∧
    NoDisconnect ((exec P sign).client.tr 12) ∧ NoDisconnect ((exec P sign).server.tr 12) := by
  have hc : (exec P sign).client.tr 12 = (run P sign).take 6 := rfl
  have hs : (exec P sign).server.tr 12 = (srun P sign).take 6 := rfl
  rw [hc, hs]
  refine ⟨⟨by simp [run], by simp [srun], by simp [run], by simp [srun]⟩, ?_, ?_⟩
  · intro e he
    simp [run] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · intro e he
    simp [srun] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

end Witness

end Handshake
end Ssh
