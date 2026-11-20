import SshRefines.Dh
import SshRefines.StrictKex
import SshRefines.RingFront
import SshRefines.Sending
import SshRefines.Data
import SshMemory.Kinds

/-! # Sending the head of the transport queue (RFC 4253 sections 7.1, 7.3, 8, 11)

`sentEffects` arms of the transport messages, one lemma each:
`sent_kexinit_spec` (our KEXINIT is out; a held KEXDH_INIT is answered now,
`receive_dh_spec`), `sent_reply_spec`, `sent_newkeys_spec` (the sending keys
switch, `finish_exchange_spec`) and `sent_nothing_spec` (UNIMPLEMENTED,
IGNORE, DEBUG). `sent_transport_spec` joins them for every transport message
(`SshSpec.Memory.transportKind`); `reachable_kinds` shows the transport
queue holds nothing else. `flushTransport_refines`: the `flushTransport`
input as a whole step, both sides: `EngineStep.flushTransport`,
`transportKeysSpent`, `transportOutputFailure`, and no step.

Two machine limits of owner decision 1 are named premises on the spec
state: `Dh.HeldFits` (answering a held KEXDH_INIT allocates and draws) and
`EpochFits` (the send epoch counter stays below 2^64 when NEWKEYS is
sent). -/

open Aeneas Aeneas.Std Result
open fictionet_engine_ssh

namespace SshRefines

open RingProofs View

variable {B N M A W : Type}

/-- The send epoch counts our NEWKEYS packets; it stays below 2^64 (owner
decision 1: counters below 2^64). -/
def EpochFits (a : SshSpec.State) : Prop := a.sendEpoch + 1 < 2 ^ 64

/-- Machine limits of answering the peer's held KEXDH_INIT `e` once our
KEXINIT is sent (owner decision 1), on the state before the send: the draw
counter stays below 2^64 and the reply's byte strings fit in memory. -/
def Dh.HeldFits (c : SshSpec.Config) (a : SshSpec.State) : Prop :=
  ∀ x n v e, a.exchange = some x → x.negotiated = some n → x.pendingDh = some e →
    a.peerIdentification = some v → ∀ k, SshSpec.kexOf n.kex = some k →
    DrawFits a ∧ Fits (c.codec.identificationBody v) ∧
      Fits (c.codec.identificationBody c.identification) ∧ Fits (c.codec.kexPayload x.own) ∧
      Fits (Dh.host c a n) ∧ Fits (Dh.signature c a x n k e)

/-- The spec state once our KEXINIT is marked sent and the held value taken. -/
def kexinitSent (a : SshSpec.State) : SshSpec.State :=
  { a with exchange := a.exchange.map (fun x => { x with ownSent := true, pendingDh := none }) }

theorem finish_exchange_spec (bi : world.Bytes B) (wi : world.World W B N M)
    (ai : world.Accounts A B) (m : Model B N M A) (c : SshSpec.Config)
    (s : engine.Ssh B W A N M) (wf : Wf s) :
    ∃ s', engine.Ssh.finish_exchange bi wi ai s = ok s' ∧ Wf s' ∧ Keeps s s' ∧
      view m c s' = SshSpec.finishExchange (view m c s) := by
  unfold engine.Ssh.finish_exchange
  cases hx : s.exchange with
  | none =>
    exact ⟨{ s with exchange := none }, by simp,
      { wf with caps := wf.caps.keep rfl rfl rfl rfl rfl rfl rfl rfl }, ⟨rfl, rfl⟩,
      by simp [SshSpec.finishExchange, view, hx]⟩
  | some x =>
    by_cases done : x.sent_newkeys = true ∧ x.received_newkeys = true
    · exact ⟨{ s with exchange := none }, by simp [done.1, done.2],
        { wf with caps := wf.caps.keep rfl rfl rfl rfl rfl rfl rfl rfl }, ⟨rfl, rfl⟩,
        by simp [SshSpec.finishExchange, view, hx, exchange, done.1, done.2]⟩
    · refine ⟨{ s with exchange := some x }, ?_,
        { wf with caps := wf.caps.keep rfl rfl rfl rfl rfl rfl rfl rfl }, ⟨rfl, rfl⟩, ?_⟩
      · cases hs : x.sent_newkeys <;> cases hr : x.received_newkeys <;> simp_all
      · cases hs : x.sent_newkeys <;> cases hr : x.received_newkeys <;>
          simp_all [SshSpec.finishExchange, view, exchange]

/-- RFC 4253 section 7.3: our NEWKEYS switches the sending keys. -/
theorem sent_newkeys_spec (bi : world.Bytes B) (wi : world.World W B N M)
    (ai : world.Accounts A B) (m : Model B N M A) (c : SshSpec.Config)
    (s : engine.Ssh B W A N M) (wf : Wf s) (laws : Laws bi wi ai m c s.world)
    (epoch : (view m c s).exchange.isSome = true → EpochFits (view m c s)) :
    ∃ s', engine.Ssh.sent_effects bi wi ai s .Newkeys = ok s' ∧ Wf s' ∧ Keeps s s' ∧
      view m c s' = SshSpec.sentEffects c (view m c s) .newkeys := by
  simp only [engine.Ssh.sent_effects]
  unfold engine.Ssh.sent_newkeys
  cases hx : s.exchange with
  | none =>
    exact ⟨s, rfl, wf, Keeps.refl s, by simp [SshSpec.sentEffects, view, hx]⟩
  | some x =>
    have fits := epoch (by simp [view, hx])
    obtain ⟨y, hy, hyv⟩ := material_copy_spec bi wi ai m c
      { s with exchange := some { x with sent_newkeys := true } } laws x.material
    obtain ⟨i, hi, hiv⟩ := ok_of_spec (U64.add_spec (x := s.send_epoch) (y := 1#u64)
      (by unfold EpochFits at fits; simp [view] at fits; scalar_tac))
    obtain ⟨sq, hsq, hsqv⟩ := restart_spec s.strict s.send_sequence
    let t : engine.Ssh B W A N M :=
      { s with send_sequence := sq, send_epoch := i, transmitted := 0#u64, sent_under_keys := 0#u64,
               key_since := s.now,
               send_material := y,
               exchange := some { x with sent_newkeys := true } }
    have wt : Wf t := { wf with caps := wf.caps.keep rfl rfl rfl rfl rfl rfl rfl rfl }
    obtain ⟨s', h, w', k, v⟩ := finish_exchange_spec bi wi ai m c t wt
    refine ⟨s', ?_, w', Keeps.trans (⟨rfl, rfl⟩ : Keeps s t) k, ?_⟩
    · simp only [engine.Ssh.exchange_material, hy, bind_ok, hi, hsq]
      exact h
    · rw [v]
      have one : (1#u64).val = 1 := rfl
      have zero : (0#u64).val = 0 := rfl
      simp only [SshSpec.sentEffects, view, hx, Option.map_some, t, hiv, one, zero, hyv, hsqv,
        exchange]

theorem sent_reply_spec (bi : world.Bytes B) (wi : world.World W B N M)
    (ai : world.Accounts A B) (m : Model B N M A) (c : SshSpec.Config)
    (s : engine.Ssh B W A N M) (wf : Wf s) (host : Ssh.Bytes) (f : Int) (sig : Ssh.Bytes) :
    ∃ s', engine.Ssh.sent_effects bi wi ai s .KexdhReply = ok s' ∧ Wf s' ∧ Keeps s s' ∧
      view m c s' = SshSpec.sentEffects c (view m c s) (.kexdhReply host f sig) := by
  simp only [engine.Ssh.sent_effects]
  cases hx : s.exchange with
  | none => exact ⟨s, rfl, wf, Keeps.refl s, by simp [SshSpec.sentEffects, view, hx]⟩
  | some x =>
    exact ⟨_, rfl, { wf with caps := wf.caps.keep rfl rfl rfl rfl rfl rfl rfl rfl }, ⟨rfl, rfl⟩,
      by simp [SshSpec.sentEffects, view, hx, exchange]⟩

/-- RFC 4253 sections 7.1, 8: our KEXINIT is out. A KEXDH_INIT that arrived
first is answered now. -/
theorem sent_kexinit_spec (bi : world.Bytes B) (wi : world.World W B N M)
    (ai : world.Accounts A B) (m : Model B N M A) (c : SshSpec.Config)
    (s : engine.Ssh B W A N M) (wf : Wf s) (laws : Laws bi wi ai m c s.world) (k : Ssh.KexInit)
    (fitsOutput : (ringList s.output).length + 1 < s.output.slots.val.length)
    (fitsNotices : (ringList s.notices).length < s.notices.slots.val.length)
    (room : ∀ x e, s.exchange = some x → x.pending_dh = some e →
      (ringList s.transport_ready).length + 2 ≤ s.transport_ready.slots.val.length)
    (fits : ∀ x e, s.exchange = some x → x.pending_dh = some e →
      Dh.AnswerFits c (kexinitSent (view m c s)) (m.num e)) :
    ∃ s', engine.Ssh.sent_effects bi wi ai s .Kexinit = ok s' ∧ Wf s' ∧ Keeps s s' ∧
      view m c s' = SshSpec.sentEffects c (view m c s) (.kexinit k) := by
  simp only [engine.Ssh.sent_effects]
  cases hx : s.exchange with
  | none =>
    exact ⟨{ s with exchange := none }, by simp,
      { wf with caps := wf.caps.keep rfl rfl rfl rfl rfl rfl rfl rfl }, ⟨rfl, rfl⟩,
      by simp [SshSpec.sentEffects, view, hx]⟩
  | some x =>
    let t : engine.Ssh B W A N M :=
      { s with exchange := some { x with own_sent := true, pending_dh := none } }
    have wt : Wf t := { wf with caps := wf.caps.keep rfl rfl rfl rfl rfl rfl rfl rfl }
    have vt : view m c t = kexinitSent (view m c s) := by
      simp [t, view, kexinitSent, hx, exchange]
    cases hd : x.pending_dh with
    | none =>
      refine ⟨t, by simp [core.option.Option.take, hd, t], wt, ⟨rfl, rfl⟩, ?_⟩
      rw [vt]
      simp [SshSpec.sentEffects, kexinitSent, view, hx, exchange, hd]
    | some e =>
      obtain ⟨s', h, w', k', v⟩ := receive_dh_spec bi wi ai m c t wt laws e fitsOutput fitsNotices
        (fun _ _ _ _ => room x e hx hd) (by rw [vt]; exact fits x e hx hd)
      refine ⟨s', by simp [core.option.Option.take, hd, t] at h ⊢; exact h, w',
        Keeps.trans (⟨rfl, rfl⟩ : Keeps s t) k', ?_⟩
      rw [v, vt]
      simp [SshSpec.sentEffects, kexinitSent, view, hx, exchange, hd]

/-- UNIMPLEMENTED, IGNORE and DEBUG change nothing once sent. -/
theorem sent_nothing_spec (bi : world.Bytes B) (wi : world.World W B N M)
    (ai : world.Accounts A B) (s : engine.Ssh B W A N M) :
    engine.Ssh.sent_effects bi wi ai s .Nothing = ok s := rfl

/-- RFC 4253 sections 7-11: the effects of sending any transport message are
the spec's (`SshSpec.sentEffects`). The room and machine limits of an
answer are asked only of a KEXINIT sent while a KEXDH_INIT waits. -/
theorem sent_transport_spec (bi : world.Bytes B) (wi : world.World W B N M)
    (ai : world.Accounts A B) (m : Model B N M A) (c : SshSpec.Config)
    (s : engine.Ssh B W A N M) (wf : Wf s) (laws : Laws bi wi ai m c s.world)
    (x : types.Msg B N) (kind : SshSpec.Memory.transportKind (msg m x) = true)
    (fitsOutput : (ringList s.output).length + 1 < s.output.slots.val.length)
    (fitsNotices : (ringList s.notices).length < s.notices.slots.val.length)
    (held : ∀ k, x = .Kexinit k → ∀ y e, s.exchange = some y → y.pending_dh = some e →
      (ringList s.transport_ready).length + 2 ≤ s.transport_ready.slots.val.length ∧
        Dh.AnswerFits c (kexinitSent (view m c s)) (m.num e))
    (epoch : x = .Newkeys → (view m c s).exchange.isSome = true → EpochFits (view m c s)) :
    ∃ sent s', engine.sent_of bi.corecloneCloneInst x = ok sent ∧
      engine.Ssh.sent_effects bi wi ai s sent = ok s' ∧ Wf s' ∧ Keeps s s' ∧
      view m c s' = SshSpec.sentEffects c (view m c s) (msg m x) := by
  cases x <;> simp [msg, SshSpec.Memory.transportKind] at kind
  case Ignore d =>
    exact ⟨_, s, by simp [engine.sent_of], sent_nothing_spec bi wi ai s, wf, Keeps.refl s,
      by simp [msg, SshSpec.sentEffects]⟩
  case Unimplemented q =>
    exact ⟨_, s, by simp [engine.sent_of], sent_nothing_spec bi wi ai s, wf, Keeps.refl s,
      by simp [msg, SshSpec.sentEffects]⟩
  case Debug always text lang =>
    exact ⟨_, s, by simp [engine.sent_of], sent_nothing_spec bi wi ai s, wf, Keeps.refl s,
      by simp [msg, SshSpec.sentEffects]⟩
  case Kexinit k =>
    obtain ⟨s', h, w', k', v⟩ := sent_kexinit_spec bi wi ai m c s wf laws (kex m k) fitsOutput
      fitsNotices (fun y e hy hd => (held k rfl y e hy hd).1)
      (fun y e hy hd => (held k rfl y e hy hd).2)
    exact ⟨_, s', by simp [engine.sent_of], h, w', k', by rw [v]; rfl⟩
  case KexdhReply host f sig =>
    obtain ⟨s', h, w', k', v⟩ := sent_reply_spec bi wi ai m c s wf (m.bytes host) (m.num f)
      (m.bytes sig)
    exact ⟨_, s', by simp [engine.sent_of], h, w', k', by rw [v]; rfl⟩
  case Newkeys =>
    obtain ⟨s', h, w', k', v⟩ := sent_newkeys_spec bi wi ai m c s wf laws (epoch rfl)
    exact ⟨_, s', by simp [engine.sent_of], h, w', k', by rw [v]; rfl⟩

/-- The number of a transport message, the reason a failure to send it
gives (RFC 4253 section 11.1: KEY_EXCHANGE_FAILED for an exchange packet),
and whether the exchange lets it out now (`SshSpec.transportSendAllowed`). -/
theorem transport_number_spec (bi : world.Bytes B) (wi : world.World W B N M)
    (ai : world.Accounts A B) (m : Model B N M A) (c : SshSpec.Config)
    (s : engine.Ssh B W A N M) (x : types.Msg B N)
    (kind : SshSpec.Memory.transportKind (msg m x) = true) :
    ∃ n, types.Msg.number x = ok n ∧
      ((20 ≤ n.val ∧ n.val ≤ 49) ↔
        (20 ≤ SshSpec.Message.number (msg m x) ∧ SshSpec.Message.number (msg m x) ≤ 49)) ∧
      engine.Ssh.transport_send_allowed bi wi ai s n =
        ok (SshSpec.transportSendAllowed (view m c s) (msg m x)) := by
  cases x <;> simp [msg, SshSpec.Memory.transportKind] at kind
  all_goals
    refine ⟨_, rfl, ?_, ?_⟩
    · simp [msg, SshSpec.Message.number, Ssh.msgNum, Ssh.encodeMsg, types.number.IGNORE,
        types.number.UNIMPLEMENTED, types.number.DEBUG, types.number.KEXINIT,
        types.number.NEWKEYS, types.number.KEXDH_REPLY]
    · unfold engine.Ssh.transport_send_allowed
      cases hx : s.exchange with
      | none => simp [SshSpec.transportSendAllowed, view, hx]
      | some y =>
        cases ho : y.own_sent <;> cases hs : y.sent_newkeys <;>
          simp [SshSpec.transportSendAllowed, view, hx, exchange, ho, hs, SshSpec.duringKex, msg,
            SshSpec.Message.number, Ssh.msgNum, Ssh.encodeMsg, types.number.IGNORE,
            types.number.UNIMPLEMENTED, types.number.DEBUG, types.number.KEXINIT,
            types.number.NEWKEYS, types.number.KEXDH_REPLY]

/-- With an exchange that has no keys yet, the transport queue has room for
the reply and NEWKEYS: it holds at most our KEXINIT besides its ordinary
messages (`SshSpec.Memory.KexOk`, `TransportBounded`). -/
theorem Rel.dhRoom {m : Model B N M A} {c : SshSpec.Config} {s : engine.Ssh B W A N M}
    {a : SshSpec.State} (r : Rel m c s a) {x : SshSpec.Exchange} (hx : a.exchange = some x)
    (hm : x.material = none) :
    (ringList s.transport_ready).length + 2 ≤ s.transport_ready.slots.val.length := by
  obtain ⟨hk, hr, hn, _, _⟩ := SshSpec.Memory.reachable_kex r.reach
  have ordinary := SshSpec.Memory.reachable_transport_bound r.reach
  unfold SshSpec.Memory.TransportBounded at ordinary
  have k1 := SshSpec.Memory.owedKexinit_le a.exchange
  rw [hx] at hk hr hn k1
  simp only [SshSpec.Memory.owedReply, SshSpec.Memory.owedNewkeys, hm, Option.isSome_none,
    Bool.false_and, Bool.false_eq_true, ↓reduceIte, Nat.le_zero] at hr hn
  have kex := SshSpec.Memory.count_kex a.transportReady
  have split := List.length_eq_countP_add_countP SshSpec.Memory.isKex (l := a.transportReady)
  have nonKex : a.transportReady.countP (fun x => ¬ SshSpec.Memory.isKex x) =
      a.transportReady.countP SshSpec.Memory.nonKex := by
    congr 1
  have hv := r.view
  subst hv
  simp only [View.view, List.length_map] at kex split nonKex ordinary hk hr hn k1 ⊢
  have ct := r.wf.caps.transportReady
  have at' := r.agrees.transportLimit
  omega

/-- A KEXINIT at the head of the transport queue: our KEXINIT is not sent,
so the exchange has no keys (`SshSpec.Memory.FlagsOk`). -/
theorem Rel.kexinitFresh {m : Model B N M A} {c : SshSpec.Config} {s : engine.Ssh B W A N M}
    {a : SshSpec.State} (r : Rel m c s a) {k : Ssh.KexInit} {tail : List SshSpec.Message}
    (head : a.transportReady = .kexinit k :: tail) {x : SshSpec.Exchange}
    (hx : a.exchange = some x) : x.material = none := by
  obtain ⟨hk, _, _, flags, _⟩ := SshSpec.Memory.reachable_kex r.reach
  rw [hx, head] at hk
  rw [hx] at flags
  obtain ⟨own, _, _⟩ := flags
  cases hm : x.material with
  | none => rfl
  | some y =>
    have sent := own (by simp [hm])
    simp [List.countP_cons, SshSpec.Memory.isKexinit, SshSpec.Memory.owedKexinit, sent] at hk

/-- The held value's machine limits carry over to the state once our KEXINIT
is marked sent: the answer reads only the identification, the exchange's
payloads and algorithms, the draw counter and the send epoch. -/
theorem Dh.HeldFits.answer {c : SshSpec.Config} {a b : SshSpec.State} (h : Dh.HeldFits c a)
    {x : SshSpec.Exchange} {e : Int} (hx : a.exchange = some x) (hd : x.pendingDh = some e)
    (exch : b.exchange = a.exchange) (peer : b.peerIdentification = a.peerIdentification)
    (draw : b.randomIndex = a.randomIndex) (epoch : b.sendEpoch = a.sendEpoch) :
    Dh.AnswerFits c (kexinitSent b) e := by
  intro y n v ⟨hy, hn, _, _, _, _, hv⟩ k hk
  simp only [kexinitSent, exch, hx, Option.map_some, Option.some.injEq] at hy
  subst hy
  simp only [kexinitSent, peer] at hv
  obtain ⟨d, f1, f2, f3, f4, f5⟩ := h x n v e hx hn hd hv k hk
  refine ⟨?_, f1, f2, f3, ?_, ?_⟩
  · simpa [DrawFits, kexinitSent, draw] using d
  · simpa [Dh.host, kexinitSent, epoch] using f4
  · simpa [Dh.signature, Dh.hash, Dh.host, Dh.ours, Dh.shared, Dh.secret,
      SshSpec.exchangeFields, kexinitSent, peer, draw, epoch] using f5

/-- RFC 4253 sections 7.1, 7.3, 8, 11 (`EngineStep.flushTransport`,
`transportOutputFailure`): the head of the transport queue is sent when the
output and notices have room, no packet awaits its size report, and the
exchange lets it out; one the codec cannot send fails the connection; the
engine waits otherwise. -/
theorem flushTransport_refines (bi : world.Bytes B) (wi : world.World W B N M)
    (ai : world.Accounts A B) (m : Model B N M A) (c : SshSpec.Config) (valid : c.Valid)
    (s : engine.Ssh B W A N M) (a : SshSpec.State) (r : Rel m c s a)
    (laws : Laws bi wi ai m c s.world) (held : Dh.HeldFits c a) (epoch : EpochFits a) :
    StepRefines bi wi ai m c .FlushTransport .flushTransport s a := by
  have hv := r.view
  subst hv
  have wf := r.wf
  have ag := r.agrees
  by_cases hc : s.closed
  · refine not_taken (by simp [step.Ssh.step, step.Ssh.on_flush_transport, hc]) ?_
    rintro ⟨t, st⟩
    cases st <;> simp_all [view]
  by_cases hu : s.unaccounted.isSome
  · refine not_taken (by simp [step.Ssh.step, step.Ssh.on_flush_transport, hc, hu]) ?_
    rintro ⟨t, st⟩
    cases st <;> simp_all [view]
  have front := front_spec s.transport_ready _ wf.transportReady
  cases hxs : ringList s.transport_ready with
  | nil =>
    refine not_taken (by simp [step.Ssh.step, step.Ssh.on_flush_transport, hc, hu, front, hxs]) ?_
    rintro ⟨t, st⟩
    cases st <;> simp_all [view]
  | cons x tail =>
    have head : (view m c s).transportReady = msg m x :: tail.map (msg m) := by
      simp [view, hxs]
    have kind : SshSpec.Memory.transportKind (msg m x) = true := by
      have kinds := SshSpec.Memory.reachable_kinds r.reach
      unfold SshSpec.Memory.KindsOk at kinds
      rw [head, List.all_cons, Bool.and_eq_true] at kinds
      exact kinds.1
    have accounted : (view m c s).unaccounted = none := by simpa [view] using hu
    have live : (view m c s).closed = false := by simpa [view] using hc
    obtain ⟨n, hn, hreason, hallowed⟩ := transport_number_spec bi wi ai m c s x kind
    have sd := sendable_spec bi wi ai m c s laws x
    have ksp := keys_spent_spec bi wi ai m c s
    cases hks : SshSpec.keysSpent (view m c s)
    case true =>
      -- RFC 4251 section 9.3.3: the last sequence number carries the DISCONNECT.
      obtain ⟨s', h, w', k, v⟩ := disconnect_live bi wi ai r (by simpa using hc) laws
        engine.KEY_EXCHANGE_FAILED
      refine taken (s' := s') (obs := .None) r
        (by simp only [step.Ssh.step, step.Ssh.on_flush_transport, hc, Bool.false_eq_true,
              ↓reduceIte, core.option.Option.is_some, hu, front, hxs, List.head?_cons, bind_ok,
              hn, sd, ksp, hks]
            simp only [h, bind_ok])
        w' k.settings k.world ?_
      have st := SshSpec.Transition.step _ .flushTransport _ valid
        (SshSpec.EngineStep.transportKeysSpent (view m c s) (msg m x) (tail.map (msg m)) live
          accounted head hks)
      rw [v, key_exchange_failed]
      simpa [observation, SshSpec.observe] using st
    have count := count_of_fresh hks
    cases hok : (c.codec.messageSendValid (msg m x) &&
        c.codec.sendFits (view m c s).sendMaterial (msg m x))
    · -- RFC 4253 sections 6.1, 8: a transport packet the codec cannot send.
      let reason : Std.U32 := if 20 ≤ n.val ∧ n.val ≤ 49 then engine.KEY_EXCHANGE_FAILED
        else engine.PROTOCOL_ERROR
      have hr : (if 20#u8 <= n then (if n <= 49#u8 then ok engine.KEY_EXCHANGE_FAILED
          else ok engine.PROTOCOL_ERROR) else ok engine.PROTOCOL_ERROR : Result Std.U32) =
          ok reason := by
        by_cases h1 : 20 ≤ n.val <;> by_cases h2 : n.val ≤ 49 <;>
          simp [reason, h1, h2, UScalar.le_equiv]
      obtain ⟨s', h, w', k, v⟩ := disconnect_live bi wi ai r (by simpa using hc) laws reason
      refine taken (s' := s') (obs := .None) r
        (by simp only [step.Ssh.step, step.Ssh.on_flush_transport, hc, Bool.false_eq_true,
              ↓reduceIte, core.option.Option.is_some, hu, front, hxs, List.head?_cons, bind_ok,
              hn, sd, ksp, hks, hok]
            simp only [hr, bind_ok, h])
        w' k.settings k.world ?_
      have bad : c.codec.messageSendValid (msg m x) = false ∨
          c.codec.sendFits (view m c s).sendMaterial (msg m x) = false := by
        cases h1 : c.codec.messageSendValid (msg m x) <;> simp_all
      have st := SshSpec.Transition.step _ .flushTransport _ valid
        (SshSpec.EngineStep.transportOutputFailure (view m c s) (msg m x) (tail.map (msg m)) live
          accounted head bad)
      have code : u32 reason = (if 20 ≤ SshSpec.Message.number (msg m x) &&
          SshSpec.Message.number (msg m x) ≤ 49 then 3 else 2) := by
        by_cases h12 : 20 ≤ n.val ∧ n.val ≤ 49
        · have := hreason.mp h12
          simp [reason, h12, key_exchange_failed, this]
        · have : ¬ (20 ≤ SshSpec.Message.number (msg m x) ∧
              SshSpec.Message.number (msg m x) ≤ 49) := fun h => h12 (hreason.mpr h)
          simp only [reason, h12, ↓reduceIte, protocol_error]
          split
          · rename_i hb
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
            exact absurd hb this
          · rfl
      rw [v, code]
      simpa [observation, SshSpec.observe] using st
    · have ors := output_room_spec bi wi ai c s wf ag
      have nrs := notice_room_spec bi wi ai c s wf ag
      obtain ⟨valid', fits'⟩ := Bool.and_eq_true_iff.mp hok
      have no : ¬ ((ringList s.output).length < c.outputLimit ∧
          (ringList s.notices).length < c.noticeLimit ∧
          SshSpec.transportSendAllowed (view m c s) (msg m x) = true) →
          ¬ ∃ t, SshSpec.EngineStep c (view m c s) .flushTransport t := by
        rintro hno ⟨t, st⟩
        cases st with
        | flushTransport m' tail' _ room notices _ head' _ allowed _ _ =>
          rw [head] at head'
          obtain ⟨rfl, -⟩ := List.cons.inj head'
          exact hno ⟨by simpa [SshSpec.outputRoom, view] using room,
            by simpa [SshSpec.noticeRoom, view] using notices, allowed⟩
        | transportKeysSpent _ _ _ _ _ spent =>
          rw [hks] at spent
          cases spent
        | transportOutputFailure m' tail' _ _ head' bad =>
          rw [head] at head'
          obtain ⟨rfl, -⟩ := List.cons.inj head'
          rcases bad with b | b <;> simp_all
      by_cases go : (ringList s.output).length < c.outputLimit ∧
          (ringList s.notices).length < c.noticeLimit ∧
          SshSpec.transportSendAllowed (view m c s) (msg m x) = true
      case neg =>
        refine not_taken ?_ (no go)
        by_cases ro : (ringList s.output).length < c.outputLimit
        · by_cases rn : (ringList s.notices).length < c.noticeLimit
          · have al : SshSpec.transportSendAllowed (view m c s) (msg m x) = false := by
              simpa [ro, rn] using go
            simp [step.Ssh.step, step.Ssh.on_flush_transport, hc, hu, front, hxs, hn, sd, ksp, hks, hok,
              ors, ro, nrs, rn, hallowed, al]
          · simp [step.Ssh.step, step.Ssh.on_flush_transport, hc, hu, front, hxs, hn, sd, ksp, hks, hok,
              ors, ro, nrs, rn]
        · simp [step.Ssh.step, step.Ssh.on_flush_transport, hc, hu, front, hxs, hn, sd, ksp, hks, hok,
            ors, ro]
      obtain ⟨ro, rn, al⟩ := go
      obtain ⟨r', hpop, hheld, hlen⟩ := pop_spec s.transport_ready _ wf.transportReady
      rw [hxs] at hpop hheld
      let s0 : engine.Ssh B W A N M := { s with transport_ready := r' }
      have w0 : Wf s0 := { wf with transportReady := ringWf_of_holds hheld,
                                   caps := wf.caps.keep rfl rfl rfl hlen rfl rfl rfl rfl }
      have co := wf.caps.output
      have cn := wf.caps.notices
      rw [← ag.outputLimit] at co
      rw [← ag.noticeLimit] at cn
      obtain ⟨s1, he, w1, k1, v1, n1, _, o1, l1⟩ := emit_spec bi wi ai m c s0 w0 laws
        (by simp only [s0]; omega) x count
      have hv1 : view m c s1 =
          SshSpec.emit { view m c s with transportReady := tail.map (msg m) } (msg m x) := by
        rw [v1]
        simp [view, s0, ringList_of_holds hheld]
      have laws1 : Laws bi wi ai m c s1.world := by rw [k1.world]; exact laws
      have sameExchange : (view m c s1).exchange = (view m c s).exchange := by rw [hv1]; rfl
      obtain ⟨sent, s2, hsent, hs2, w2, k2, v2⟩ := sent_transport_spec bi wi ai m c s1 w1 laws1 x
        kind (by rw [o1, l1]; simp only [s0]; omega) (by rw [n1]; simp only [s0]; omega)
        (by
          intro k hk y e hy hd
          subst hk
          have hy' : (view m c s).exchange = some (exchange m y) := by
            rw [← sameExchange]; simp [view, hy]
          have hm : (exchange m y).material = none :=
            r.kexinitFresh (k := kex m k) (by rw [head]; rfl) hy'
          have room := r.dhRoom hy' hm
          have tl : (ringList s1.transport_ready).length + 1 =
              (ringList s.transport_ready).length := by
            have := congrArg List.length (congrArg SshSpec.State.transportReady hv1)
            simp only [view, List.length_map, SshSpec.emit] at this
            rw [this, hxs]; rfl
          have slots : s1.transport_ready.slots.val.length =
              s.transport_ready.slots.val.length := by
            rw [w1.caps.transportReady, wf.caps.transportReady, k1.settings]
          refine ⟨by omega, ?_⟩
          have hd' : (exchange m y).pendingDh = some (m.num e) := by simp [exchange, hd]
          exact held.answer hy' hd' (by rw [sameExchange]) (by rw [hv1]; rfl) (by rw [hv1]; rfl)
            (by rw [hv1]; rfl))
        (by
          intro _ _
          have := epoch
          unfold EpochFits at this ⊢
          rw [hv1]
          exact this)
      have hcf : s.closed = false := by simpa using hc
      have eta : ({ s with closed := false, transport_ready := r' } : engine.Ssh B W A N M) = s0 := by
        simp only [s0, ← hcf]
      refine taken (s' := s2) (obs := .None) r
        (by simp [step.Ssh.step, step.Ssh.on_flush_transport, hc, hu, front, hxs, hn, sd, ksp, hks, hok,
          ors, ro, nrs, rn, hallowed, al, engine.Ssh.flush_transport, hpop, hsent, eta, he, hs2])
        w2 (k2.settings.trans k1.settings) (k2.world.trans k1.world) ?_
      have st := SshSpec.Transition.step _ .flushTransport _ valid
        (SshSpec.EngineStep.flushTransport (view m c s) (msg m x) (tail.map (msg m)) live
          (by simpa [SshSpec.outputRoom, view] using ro)
          (by simpa [SshSpec.noticeRoom, view] using rn) accounted head hks al valid' fits')
      have after : view m c s2 = SshSpec.flushTransport c (view m c s) := by
        rw [v2, hv1]
        simp only [SshSpec.flushTransport, head]
      rw [after]
      simpa [observation, SshSpec.observe] using st

end SshRefines

#print axioms SshRefines.flushTransport_refines
#print axioms SshRefines.sent_transport_spec
#print axioms SshRefines.receive_dh_spec
#print axioms SshSpec.Memory.reachable_kinds
