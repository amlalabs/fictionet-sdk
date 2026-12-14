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


end Handshake
end Ssh
