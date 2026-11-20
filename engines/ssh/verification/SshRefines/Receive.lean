import SshRefines.Flush
import SshRefines.Negotiate
import SshRefines.StrictKex

/-! # Receiving a transport message (RFC 4253 sections 6.4, 7.1, 7.3, 11)

`receive_kexinit_spec`: the peer's KEXINIT starts an exchange if none is
running, then is refused (a second KEXINIT, no common algorithm) or taken
with its negotiated algorithms and guess flag (`SshSpec.receiveKexinit`).
`receive_newkeys_spec`: the peer's NEWKEYS switches the receive keys
(`SshSpec.receiveNewkeys`). Both act on the state after the receive
sequence number is advanced, so they take the room they use as premises. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_ssh

namespace SshRefines

open RingProofs View

variable {B N M A W : Type}

/-- Output and notice room carry over a step that keeps those two queues
(their views) and the settings. -/
theorem room_carries {m : Model B N M A} {c : SshSpec.Config} {s t : engine.Ssh B W A N M}
    (ws : Wf s) (wt : Wf t) (k : Keeps s t)
    (ho : (view m c t).output = (view m c s).output)
    (hn : (view m c t).notices = (view m c s).notices) :
    (ringList t.output).length = (ringList s.output).length ∧
      t.output.slots.val.length = s.output.slots.val.length ∧
      (ringList t.notices).length = (ringList s.notices).length ∧
      t.notices.slots.val.length = s.notices.slots.val.length := by
  have lo := congrArg List.length ho
  have ln := congrArg List.length hn
  simp only [view, List.length_map] at lo ln
  refine ⟨lo, ?_, ln, ?_⟩
  · rw [wt.caps.output, ws.caps.output, k.settings]
  · rw [wt.caps.notices, ws.caps.notices, k.settings]

/-- The exchange once the peer's KEXINIT is taken (`accept_kexinit`). -/
def acceptedExchange (x : engine.Exchange B N M) (k : types.KexInit B) (payload : B) (n : types.Negotiated B) (skip : Bool) : engine.Exchange B N M := { x with peer := some k, peer_payload := payload, negotiated := some n, skip_next := skip }

/-- RFC 4253 sections 7.1, 9: the peer's KEXINIT. A new exchange starts first
when none is running (one draw, our KEXINIT queued). -/
theorem receive_kexinit_spec (bi : world.Bytes B) (wi : world.World W B N M)
    (ai : world.Accounts A B) (m : Model B N M A) (c : SshSpec.Config)
    (s : engine.Ssh B W A N M) (wf : Wf s) (laws : Laws bi wi ai m c s.world)
    (fitsOutput : (ringList s.output).length + 1 < s.output.slots.val.length)
    (fitsNotices : (ringList s.notices).length < s.notices.slots.val.length)
    (fresh : s.exchange = none → DrawFits (view m c s) ∧
      (ringList s.transport_ready).length < s.transport_ready.slots.val.length)
    (k : types.KexInit B) (payload : B) :
    ∃ s', engine.Ssh.receive_kexinit bi wi ai s k payload = ok s' ∧ Wf s' ∧ Keeps s s' ∧
      view m c s' = SshSpec.receiveKexinit c (view m c s) (kex m k) (m.bytes payload) := by
  -- The exchange the KEXINIT joins.
  obtain ⟨s1, h1, w1, k1, v1⟩ : ∃ s1, (if core.option.Option.is_none s.exchange then
      engine.Ssh.begin_exchange bi wi ai s else ok s) = ok s1 ∧ Wf s1 ∧ Keeps s s1 ∧
      view m c s1 = (if (view m c s).exchange.isNone then SshSpec.beginExchange c (view m c s)
        else view m c s) := by
    cases hx : s.exchange with
    | none =>
      obtain ⟨draw, room⟩ := fresh hx
      obtain ⟨s1, h, w, kk, v⟩ := begin_exchange_spec bi wi ai m c s wf laws draw room
      exact ⟨s1, by simpa [core.option.Option.is_none] using h, w, kk, by simp [view, hx] at v ⊢; exact v⟩
    | some x =>
      exact ⟨s, by simp [core.option.Option.is_none], wf, Keeps.refl s, by simp [view, hx]⟩
  have laws1 : Laws bi wi ai m c s1.world := k1.world ▸ laws
  -- Strict KEX sections 3.1, 3.2: the markers of the first KEXINITs.
  obtain ⟨b, st, ei, hf, hfv⟩ := first_kexinit_refused_spec bi wi ai m c s1 laws1 k
  set s2 : engine.Ssh B W A N M := { s1 with strict := st, ext_info := ei } with hs2
  have w2 : Wf s2 := { w1 with caps := w1.caps.keep rfl rfl rfl rfl rfl rfl rfl rfl }
  have k2 : Keeps s s2 := k1.trans ⟨rfl, rfl⟩
  have room2 : (ringList s2.output).length = (ringList s.output).length ∧
      s2.output.slots.val.length = s.output.slots.val.length ∧
      (ringList s2.notices).length = (ringList s.notices).length ∧
      s2.notices.slots.val.length = s.notices.slots.val.length := by
    refine room_carries (m := m) (c := c) wf w2 k2 ?_ ?_
    · exact (show (view m c s2).output = (view m c s1).output from rfl).trans
        (by rw [v1]; split <;> rfl)
    · exact (show (view m c s2).notices = (view m c s1).notices from rfl).trans
        (by rw [v1]; split <;> rfl)
  obtain ⟨ro1, so1, rn1, sn1⟩ := room2
  have laws2 : Laws bi wi ai m c s2.world := k2.world ▸ laws
  have eta : ∀ o, s2.exchange = o → { s2 with exchange := o } = s2 := by
    intro o ho; subst ho; rfl
  have dis : ∀ reason, ∃ s', engine.Ssh.disconnect bi wi ai s2 reason = ok s' ∧ Wf s' ∧
      Keeps s s' ∧ view m c s' = SshSpec.disconnect (view m c s2) (u32 reason) := by
    intro reason
    obtain ⟨s', h, w, kk, v⟩ := disconnect_spec bi wi ai m c s2 w2 laws2 (by omega) (by omega)
      reason
    exact ⟨s', h, w, k2.trans kk, v⟩
  unfold engine.Ssh.receive_kexinit SshSpec.receiveKexinit
  simp only [h1, bind_ok, hf]
  rw [← v1, ← hfv]
  cases b with
  | true =>
    obtain ⟨s', h, w, kk, v⟩ := dis engine.PROTOCOL_ERROR
    refine ⟨s', by simpa using h, w, kk, ?_⟩
    rw [v, protocol_error]
    rfl
  | false =>
  simp only [Bool.false_eq_true, ↓reduceIte]
  cases hx : s2.exchange with
  | none =>
    obtain ⟨s', h, w, kk, v⟩ := dis engine.KEY_EXCHANGE_FAILED
    refine ⟨s', ?_, w, kk, ?_⟩
    · simpa [hx, eta none hx] using h
    · rw [v, key_exchange_failed]
      simp [view, hx]
  | some x =>
    have vx : (view m c s2).exchange = some (exchange m x) := by simp [view, hx]
    simp only [vx]
    cases hp : x.peer with
    | some p =>
      obtain ⟨s', h, w, kk, v⟩ := dis engine.PROTOCOL_ERROR
      refine ⟨s', ?_, w, kk, ?_⟩
      · simpa [core.option.Option.is_some, hp, hx, eta _ hx] using h
      · rw [v, protocol_error]
        simp [exchange, hp]
    | none =>
      obtain ⟨r, hr, hrv⟩ := negotiate_spec laws2 k x.own
      have peerNone : (exchange m x).peer.isSome = false := by simp [exchange, hp]
      simp only [peerNone, Bool.false_eq_true, ↓reduceIte]
      have own : (exchange m x).own = kex m x.own := rfl
      rw [own, ← hrv]
      cases r with
      | none =>
        obtain ⟨s', h, w, kk, v⟩ := dis engine.KEY_EXCHANGE_FAILED
        refine ⟨s', ?_, w, kk, ?_⟩
        · simpa [core.option.Option.is_some, hp, hr, hx, eta _ hx] using h
        · rw [v, key_exchange_failed]
          rfl
      | some n =>
        have hn : SshSpec.negotiate (kex m k) (kex m x.own) = some (negotiated m n) := by
          rw [← hrv]; rfl
        have wg := wrong_guess_spec laws2 k x.own n hn
        refine ⟨{ s2 with exchange := some (acceptedExchange x k payload n (SshSpec.wrongGuess (kex m k) (kex m x.own))) },
          ?_, { w2 with caps := w2.caps.keep rfl rfl rfl rfl rfl rfl rfl rfl }, k2.trans ⟨rfl, rfl⟩,
          ?_⟩
        · simp [core.option.Option.is_some, hp, hr, engine.Ssh.accept_kexinit, wg,
            acceptedExchange, hx]
        · simp [view, exchange, hx, acceptedExchange]

/-- RFC 4253 section 7.3: the peer's NEWKEYS switches the receive keys, once
our reply is sent; otherwise a protocol error. -/
theorem receive_newkeys_spec (bi : world.Bytes B) (wi : world.World W B N M)
    (ai : world.Accounts A B) (m : Model B N M A) (c : SshSpec.Config)
    (s : engine.Ssh B W A N M) (wf : Wf s) (laws : Laws bi wi ai m c s.world)
    (fitsOutput : (ringList s.output).length + 1 < s.output.slots.val.length)
    (fitsNotices : (ringList s.notices).length < s.notices.slots.val.length)
    (epoch : ∀ x keys, (view m c s).exchange = some x → x.material = some keys →
      x.receivedNewkeys = false → x.replySent = true → (view m c s).receiveEpoch + 1 < 2 ^ 64) :
    ∃ s', engine.Ssh.receive_newkeys bi wi ai s = ok s' ∧ Wf s' ∧ Keeps s s' ∧
      view m c s' = SshSpec.receiveNewkeys (view m c s) := by
  obtain ⟨s2, h2, w2, k2, v2⟩ := disconnect_spec bi wi ai m c s wf laws fitsOutput fitsNotices
    engine.PROTOCOL_ERROR
  rw [protocol_error] at v2
  have eta : ∀ o, s.exchange = o → { s with exchange := o } = s := by
    intro o ho; cases s; simp_all
  unfold engine.Ssh.receive_newkeys SshSpec.receiveNewkeys
  cases hx : s.exchange with
  | none =>
    refine ⟨s2, ?_, w2, k2, ?_⟩
    · simp [eta none hx]; exact h2
    · rw [v2]; simp [view, hx]
  | some x =>
    have vx : (view m c s).exchange = some (exchange m x) := by simp [view, hx]
    rw [vx]
    cases hm : x.material with
    | none =>
      have keys : (if x.received_newkeys then ok none else if x.reply_sent then
          engine.Ssh.material_copy bi wi ai s x.material else ok none) =
          (ok none : Result (Option M)) := by
        split
        · rfl
        · split
          · simp [engine.Ssh.material_copy, hm]
          · rfl
      refine ⟨s2, ?_, w2, k2, ?_⟩
      · simp [keys, eta _ hx]; exact h2
      · rw [v2]; simp [exchange, hm]
    | some y =>
      by_cases bad : x.received_newkeys = true ∨ x.reply_sent = false
      · have keys : (if x.received_newkeys then ok none else if x.reply_sent then
            engine.Ssh.material_copy bi wi ai s x.material else ok none) =
            (ok none : Result (Option M)) := by
          rcases bad with b | b <;> simp [b]
        refine ⟨s2, ?_, w2, k2, ?_⟩
        · simp [keys, eta _ hx]; exact h2
        · rw [v2]
          rcases bad with b | b <;> simp [exchange, hm, b]
      · have hr : x.received_newkeys = false := by
          cases h : x.received_newkeys <;> simp_all
        have hs : x.reply_sent = true := by
          cases h : x.reply_sent <;> simp_all
        obtain ⟨z, hz, hzv⟩ := material_copy_spec bi wi ai m c s laws x.material
        rw [hm] at hzv
        obtain ⟨z', rfl⟩ : ∃ z', z = some z' := by
          cases z with
          | none => simp at hzv
          | some z' => exact ⟨z', rfl⟩
        obtain ⟨i, hi, hiv⟩ := ok_of_spec (U64.add_spec (x := s.receive_epoch) (y := 1#u64)
          (by
            have e := epoch (exchange m x) (m.material y) (by simp [view, hx]) (by simp [exchange, hm])
              (by simp [exchange, hr]) (by simp [exchange, hs])
            simp [view] at e; scalar_tac))
        obtain ⟨sq, hsq, hsqv⟩ := restart_spec s.strict s.receive_sequence
        obtain ⟨ei, hei, heiv⟩ := ext_info_at_newkeys_spec s.ext_info
        let t : engine.Ssh B W A N M :=
          { s with receive_sequence := sq, receive_epoch := i, receive_keys_at := sq,
                   ext_info := ei, receive_material := some z',
                   exchange := some { x with received_newkeys := true } }
        have wt : Wf t := { wf with caps := wf.caps.keep rfl rfl rfl rfl rfl rfl rfl rfl }
        obtain ⟨s', h, w', k', v⟩ := finish_exchange_spec bi wi ai m c t wt
        refine ⟨s', ?_, w', Keeps.trans (⟨rfl, rfl⟩ : Keeps s t) k', ?_⟩
        · simpa [hr, hs, hz, hi, hsq, hei, t] using h
        · rw [v]
          have one : (1#u64).val = 1 := rfl
          simp only [view, t, hiv, one, Option.map_some, exchange, hsqv, heiv] at hzv ⊢
          simp [hm, hr, hs, hzv]

end SshRefines

#print axioms SshRefines.receive_kexinit_spec
#print axioms SshRefines.receive_newkeys_spec
