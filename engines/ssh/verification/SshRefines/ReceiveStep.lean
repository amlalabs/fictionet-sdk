import SshRefines.Receive
import SshRefines.Accounting

/-! # The receive step (RFC 4253 sections 6.4, 7.1, 7.3, 9, 11)

`receive_message_spec`: the dispatch of one received message
(`SshSpec.receiveMessage`): DISCONNECT stops, IGNORE and UNIMPLEMENTED
do nothing, an always-display DEBUG becomes a notice of the world's
filtered text, the three exchange messages go to their handlers, and every
other message waits in the inbox, marked with the place it came in (RFC
8308 section 2.4). `receive_packet_spec`: the sequence number advances
(modulo 2^32), strict KEX refuses a message outside the initial exchange,
and the packet after a wrong guess is skipped (`SshSpec.receivePacket`).
`receive_spec`: then an exchange starts if rekeying is due (RFC 4344
section 3.1). `receive_refines`, both sides: the Rust takes the input
exactly when `EngineStep.receive` is enabled.

Machine limits (owner decision 1), on the spec state and asked only where
the Rust computes with them (`ReceiveFits`): the draw of a new exchange,
the receive epoch of a taken NEWKEYS, and the answer to a KEXDH_INIT
(`Dh.AnswerFits`). The transport room of a rekey the receive starts comes
from the spec's reachable bounds of the state after the step. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_ssh

namespace SshRefines

open RingProofs View

variable {B N M A W : Type}

theorem may_receive_service_spec (bi : world.Bytes B) (wi : world.World W B N M)
    (ai : world.Accounts A B) (m : Model B N M A) (c : SshSpec.Config)
    (s : engine.Ssh B W A N M) :
    engine.Ssh.may_receive_service bi wi ai s = ok (SshSpec.mayReceiveService (view m c s)) := by
  unfold engine.Ssh.may_receive_service SshSpec.mayReceiveService
  cases hm : s.receive_material with
  | none => simp [view, hm, core.option.Option.is_none]
  | some x =>
    cases hx : s.exchange with
    | none => simp [view, hm, hx, core.option.Option.is_none]
    | some y =>
      cases hp : y.peer <;> cases hn : y.received_newkeys <;>
        simp [view, hm, hx, hp, hn, exchange, core.option.Option.is_none]

/-- A message waits in the inbox, with whether service traffic was allowed
and the place it came in. -/
theorem queue_inbound_spec (bi : world.Bytes B) (wi : world.World W B N M)
    (ai : world.Accounts A B) (m : Model B N M A) (c : SshSpec.Config)
    (s : engine.Ssh B W A N M) (wf : Wf s)
    (room : (ringList s.inbox).length < s.inbox.slots.val.length)
    (x : types.Msg B N) (payload : B) (seq : Std.U32) (pl : engine.Place) :
    ∃ s', engine.Ssh.queue_inbound bi wi ai s x payload seq pl = ok s' ∧ Wf s' ∧ Keeps s s' ∧
      view m c s' = { view m c s with inbox := (view m c s).inbox ++
        [⟨⟨msg m x, m.bytes payload⟩, u32 seq, SshSpec.mayReceiveService (view m c s),
          place pl⟩] } := by
  obtain ⟨r', hpush, hheld, hlen⟩ := push_spec s.inbox _ wf.inbox
    ({ message := x, payload, sequence := seq,
       service_allowed := SshSpec.mayReceiveService (view m c s),
       place := pl } : engine.Inbound B N) room
  refine ⟨{ s with inbox := r' }, ?_,
    { wf with inbox := ringWf_of_holds hheld,
              caps := wf.caps.keep rfl rfl rfl rfl rfl hlen rfl rfl }, ⟨rfl, rfl⟩, ?_⟩
  · simp [engine.Ssh.queue_inbound, may_receive_service_spec bi wi ai m c s, hpush]
  · simp [view, ringList_of_holds hheld, inbound]

/-- RFC 8308 section 2.4: a service message waits in the inbox with the
place it came in (`SshSpec.placeOf`). -/
theorem receive_other_spec (bi : world.Bytes B) (wi : world.World W B N M)
    (ai : world.Accounts A B) (m : Model B N M A) (c : SshSpec.Config)
    (s : engine.Ssh B W A N M) (wf : Wf s)
    (room : (ringList s.inbox).length < s.inbox.slots.val.length)
    (x : types.Msg B N) (payload : B) (seq : Std.U32) (ei : engine.ExtInfo) :
    ∃ s', engine.Ssh.receive_other bi wi ai s x payload seq ei = ok s' ∧ Wf s' ∧ Keeps s s' ∧
      view m c s' = { view m c s with inbox := (view m c s).inbox ++
        [⟨⟨msg m x, m.bytes payload⟩, u32 seq, SshSpec.mayReceiveService (view m c s),
          SshSpec.placeOf (extInfo ei) (SshSpec.Message.number (msg m x))⟩] } := by
  obtain ⟨n, hn, hnv⟩ := number_spec m x
  obtain ⟨pl, hpl, hplv⟩ := place_of_spec ei n
  obtain ⟨s', h, w, k, v⟩ := queue_inbound_spec bi wi ai m c s wf room x payload seq pl
  refine ⟨s', by simp [engine.Ssh.receive_other, hn, hpl, h], w, k, ?_⟩
  rw [v, hplv, hnv]

/-- What `receive_message` reads and uses beyond the dispatch: room for a
disconnect, a notice and an inbox entry, and the room and machine limits of
the three exchange handlers. -/
structure DispatchRoom (bi : world.Bytes B) (wi : world.World W B N M) (ai : world.Accounts A B)
    (m : Model B N M A) (c : SshSpec.Config) (s : engine.Ssh B W A N M) (x : types.Msg B N) :
    Prop where
  output : (ringList s.output).length + 1 < s.output.slots.val.length
  notices : (ringList s.notices).length < s.notices.slots.val.length
  inbox : (ringList s.inbox).length < s.inbox.slots.val.length
  display : ∀ text lang, x = .Debug true text lang → Fits (c.codec.filterDisplay (m.bytes text))
  fresh : ∀ k, x = .Kexinit k → s.exchange = none → DrawFits (view m c s) ∧
    (ringList s.transport_ready).length < s.transport_ready.slots.val.length
  dhRoom : ∀ e, x = .KexdhInit e → ∀ y n v, Dh.Answers (view m c s) y n v →
    (ringList s.transport_ready).length + 2 ≤ s.transport_ready.slots.val.length
  dhFits : ∀ e, x = .KexdhInit e → Dh.AnswerFits c (view m c s) (m.num e)
  epoch : x = .Newkeys → ∀ y keys, (view m c s).exchange = some y → y.material = some keys →
    y.receivedNewkeys = false → y.replySent = true → (view m c s).receiveEpoch + 1 < 2 ^ 64

/-- One received message, dispatched as `SshSpec.receiveMessage` dispatches it. -/
theorem receive_message_spec (bi : world.Bytes B) (wi : world.World W B N M)
    (ai : world.Accounts A B) (m : Model B N M A) (c : SshSpec.Config)
    (s : engine.Ssh B W A N M) (wf : Wf s) (laws : Laws bi wi ai m c s.world)
    (x : types.Msg B N) (payload : B) (seq : Std.U32) (ei : engine.ExtInfo)
    (room : DispatchRoom bi wi ai m c s x) :
    ∃ s', engine.Ssh.receive_message bi wi ai s x payload seq ei = ok s' ∧ Wf s' ∧ Keeps s s' ∧
      view m c s' = SshSpec.receiveMessage c (view m c s) ⟨msg m x, m.bytes payload⟩ (u32 seq)
        (extInfo ei) := by
  have queue := receive_other_spec bi wi ai m c s wf room.inbox x payload seq ei
  cases x
  case Disconnect reason desc lang =>
    obtain ⟨s', h, w, k, v⟩ := stop_spec bi wi ai m c s wf (by have := room.output; omega)
      room.notices reason
    exact ⟨s', by simpa [engine.Ssh.receive_message] using h, w, k, by rw [v]; rfl⟩
  case Ignore => exact ⟨s, rfl, wf, Keeps.refl s, rfl⟩
  case Unimplemented => exact ⟨s, rfl, wf, Keeps.refl s, rfl⟩
  case Debug always text lang =>
    cases always
    · exact ⟨s, rfl, wf, Keeps.refl s, rfl⟩
    · obtain ⟨t, ht, htv⟩ := laws.filterDisplay text (room.display text lang rfl)
      obtain ⟨r', hpush, hheld, hlen⟩ := push_spec s.notices _ wf.notices
        (types.Notice.Display t) room.notices
      refine ⟨{ s with notices := r' }, ?_,
        { wf with notices := ringWf_of_holds hheld,
                  caps := wf.caps.keep rfl rfl hlen rfl rfl rfl rfl rfl }, ⟨rfl, rfl⟩, ?_⟩
      · simp [engine.Ssh.receive_message, ht, hpush]
      · simp [SshSpec.receiveMessage, view, ringList_of_holds hheld, notice, htv, msg]
  case Kexinit k =>
    obtain ⟨s', h, w, kk, v⟩ := receive_kexinit_spec bi wi ai m c s wf laws room.output
      room.notices (room.fresh k rfl) k payload
    exact ⟨s', h, w, kk, by rw [v]; rfl⟩
  case KexdhInit e =>
    obtain ⟨s', h, w, kk, v⟩ := receive_dh_spec bi wi ai m c s wf laws e room.output
      room.notices (room.dhRoom e rfl) (room.dhFits e rfl)
    exact ⟨s', h, w, kk, by rw [v]; rfl⟩
  case Newkeys =>
    obtain ⟨s', h, w, kk, v⟩ := receive_newkeys_spec bi wi ai m c s wf laws room.output
      room.notices (room.epoch rfl)
    exact ⟨s', h, w, kk, by rw [v]; rfl⟩
  all_goals
    obtain ⟨s', h, w, kk, v⟩ := queue
    exact ⟨s', h, w, kk, by rw [v]; rfl⟩

/-- The state once the receive sequence number advances (modulo 2^32). -/
def bumped (s : engine.Ssh B W A N M) : engine.Ssh B W A N M := { s with receive_sequence := core.num.U32.wrapping_add s.receive_sequence 1#u32 }

/-- The state once the receive sequence number advances and the packet takes
the place it came in. -/
def advanced (s : engine.Ssh B W A N M) (ei : engine.ExtInfo) : engine.Ssh B W A N M :=
  { s with receive_sequence := core.num.U32.wrapping_add s.receive_sequence 1#u32,
           ext_info := ei }

theorem view_bumped (m : Model B N M A) (c : SshSpec.Config) (s : engine.Ssh B W A N M) :
    view m c (bumped s) = { view m c s with receiveSequence := (view m c s).receiveSequence + 1 } := by
  simp [bumped, view, u32_succ]

theorem view_advanced (m : Model B N M A) (c : SshSpec.Config) (s : engine.Ssh B W A N M)
    (ei : engine.ExtInfo) :
    view m c (advanced s ei) = { view m c s with
      receiveSequence := (view m c s).receiveSequence + 1, extInfo := extInfo ei } := by
  simp [advanced, view, u32_succ]

/-- RFC 4253 section 7.1 (`SshSpec.skipping`): the next packet is the
discarded wrong guess. -/
theorem skipping_spec (bi : world.Bytes B) (wi : world.World W B N M)
    (ai : world.Accounts A B) (m : Model B N M A) (c : SshSpec.Config)
    (s : engine.Ssh B W A N M) :
    engine.Ssh.skipping bi wi ai s = ok (SshSpec.skipping (view m c s)) := by
  unfold engine.Ssh.skipping SshSpec.skipping
  cases hx : s.exchange <;> simp [view, hx, exchange]

/-- Strict KEX section 3.2 (`SshSpec.strictRefuses`). -/
theorem strict_refuses_spec (bi : world.Bytes B) (wi : world.World W B N M)
    (ai : world.Accounts A B) (m : Model B N M A) (c : SshSpec.Config)
    (s : engine.Ssh B W A N M) (n : Std.U8) :
    engine.Ssh.strict_refuses bi wi ai s n = ok (SshSpec.strictRefuses (view m c s) n.val) := by
  have sk := skipping_spec bi wi ai m c s
  unfold engine.Ssh.strict_refuses SshSpec.strictRefuses
  cases hs : s.strict with
  | Off =>
    have vs : (view m c s).strict = .off := by simp [view, hs, strict]
    simp [vs]
  | On =>
    have vs : (view m c s).strict = .on := by simp [view, hs, strict]
    have vm : (view m c s).receiveMaterial.isNone = s.receive_material.isNone := by
      cases hm : s.receive_material <;> simp [view, hm]
    simp only [sk, bind_ok, vs, vm, initial_kex_message_spec, kex_method_message_spec]
    cases SshSpec.skipping (view m c s) <;> cases s.receive_material <;>
      simp [core.option.Option.is_none]


/-- RFC 4253 sections 6.4, 7.1 and strict KEX section 3.2: every packet
advances the receive sequence number; strict KEX refuses a message outside
the initial exchange; the packet after a wrong guess is skipped, every other
one is dispatched (`SshSpec.receivePacket`). -/
theorem receive_packet_spec (bi : world.Bytes B) (wi : world.World W B N M)
    (ai : world.Accounts A B) (m : Model B N M A) (c : SshSpec.Config)
    (s : engine.Ssh B W A N M) (wf : Wf s) (laws : Laws bi wi ai m c s.world)
    (x : types.Msg B N) (payload : B)
    (fitsOutput : (ringList s.output).length + 1 < s.output.slots.val.length)
    (fitsNotices : (ringList s.notices).length < s.notices.slots.val.length)
    (room : (∀ y, s.exchange = some y → y.skip_next = false) →
      ∀ ei, DispatchRoom bi wi ai m c (advanced s ei) x) :
    ∃ s', engine.Ssh.receive_packet bi wi ai s x payload = ok s' ∧ Wf s' ∧ Keeps s s' ∧
      view m c s' = SshSpec.receivePacket c (view m c s) ⟨msg m x, m.bytes payload⟩ := by
  have wb : Wf (bumped s) := { wf with caps := wf.caps.keep rfl rfl rfl rfl rfl rfl rfl rfl }
  have lift_eq : lift (core.num.U32.wrapping_add s.receive_sequence 1#u32) =
      ok (core.num.U32.wrapping_add s.receive_sequence 1#u32) := rfl
  obtain ⟨n, hn, hnv⟩ := number_spec m x
  have refuse := strict_refuses_spec bi wi ai m c (bumped s) n
  rw [view_bumped, hnv] at refuse
  unfold SshSpec.receivePacket
  cases hr : SshSpec.strictRefuses { view m c s with
      receiveSequence := (view m c s).receiveSequence + 1 } (SshSpec.Message.number (msg m x)) with
  | true =>
    obtain ⟨s', h, w, k, v⟩ := disconnect_spec bi wi ai m c (bumped s) wb laws fitsOutput
      fitsNotices engine.PROTOCOL_ERROR
    refine ⟨s', ?_, w, (⟨rfl, rfl⟩ : Keeps s (bumped s)).trans k, ?_⟩
    · simp only [engine.Ssh.receive_packet, lift_eq, bind_ok, hn]
      rw [show { s with receive_sequence := core.num.U32.wrapping_add s.receive_sequence 1#u32 } =
        bumped s from rfl, refuse, hr]
      simpa using h
    · rw [v, view_bumped, protocol_error]
      simp [hr]
  | false =>
  obtain ⟨ei, hei, heiv⟩ := ext_info_after_spec s.ext_info
  have wa : Wf (advanced s ei) := { wf with caps := wf.caps.keep rfl rfl rfl rfl rfl rfl rfl rfl }
  have base : engine.Ssh.receive_packet bi wi ai s x payload =
      match s.exchange with
      | none => engine.Ssh.receive_message bi wi ai (advanced s ei) x payload s.receive_sequence
          s.ext_info
      | some y =>
        if y.skip_next then
          ok { s with receive_sequence := core.num.U32.wrapping_add s.receive_sequence 1#u32,
                      ext_info := ei, exchange := some { y with skip_next := false } }
        else engine.Ssh.receive_message bi wi ai (advanced s ei) x payload s.receive_sequence
          s.ext_info := by
    simp only [engine.Ssh.receive_packet, lift_eq, bind_ok, hn]
    rw [show { s with receive_sequence := core.num.U32.wrapping_add s.receive_sequence 1#u32 } =
      bumped s from rfl, refuse, hr]
    simp only [Bool.false_eq_true, ↓reduceIte, hei, bind_ok]
    rfl
  rw [base]
  simp only [hr, Bool.false_eq_true, ↓reduceIte]
  have go : (∀ y, s.exchange = some y → y.skip_next = false) →
      ∃ s', engine.Ssh.receive_message bi wi ai (advanced s ei) x payload s.receive_sequence
          s.ext_info = ok s' ∧ Wf s' ∧ Keeps s s' ∧
        view m c s' = SshSpec.receiveMessage c { view m c s with
          receiveSequence := (view m c s).receiveSequence + 1,
          extInfo := SshSpec.extInfoAfter (view m c s).extInfo }
          ⟨msg m x, m.bytes payload⟩ (view m c s).receiveSequence (view m c s).extInfo := by
    intro noSkip
    obtain ⟨s', h, w, k, v⟩ := receive_message_spec bi wi ai m c (advanced s ei) wa laws x payload
      s.receive_sequence s.ext_info (room noSkip ei)
    refine ⟨s', h, w, (⟨rfl, rfl⟩ : Keeps s (advanced s ei)).trans k, ?_⟩
    rw [v, view_advanced, heiv]
    rfl
  cases hx : s.exchange with
  | none =>
    obtain ⟨s', h, w, k, v⟩ := go (fun y hy => by simp [hx] at hy)
    refine ⟨s', h, w, k, ?_⟩
    rw [v]
    simp [view, hx]
  | some y =>
    have vx : (view m c s).exchange = some (exchange m y) := by simp [view, hx]
    simp only [vx]
    cases hs : y.skip_next with
    | true =>
      refine ⟨_, rfl, { wf with caps := wf.caps.keep rfl rfl rfl rfl rfl rfl rfl rfl },
        ⟨rfl, rfl⟩, ?_⟩
      simp [view, exchange, hs, u32_succ, heiv]
    | false =>
      obtain ⟨s', h, w, k, v⟩ := go (by simp [hx, hs])
      refine ⟨s', by simpa [hs] using h, w, k, ?_⟩
      rw [v]
      simp [view, hx, exchange, hs]

/-- RFC 4253 sections 6.4, 7.1, 9, 11, RFC 4344 section 3.1: the packet is
taken, then an exchange starts if rekeying is now due
(`SshSpec.receive`). -/
theorem receive_spec (bi : world.Bytes B) (wi : world.World W B N M)
    (ai : world.Accounts A B) (m : Model B N M A) (c : SshSpec.Config)
    (s : engine.Ssh B W A N M) (wf : Wf s) (laws : Laws bi wi ai m c s.world)
    (x : types.Msg B N) (payload : B)
    (fitsOutput : (ringList s.output).length + 1 < s.output.slots.val.length)
    (fitsNotices : (ringList s.notices).length < s.notices.slots.val.length)
    (room : (∀ y, s.exchange = some y → y.skip_next = false) →
      ∀ ei, DispatchRoom bi wi ai m c (advanced s ei) x)
    (rekey : ∀ t : engine.Ssh B W A N M, Wf t → Keeps s t →
      view m c t = SshSpec.receivePacket c (view m c s) ⟨msg m x, m.bytes payload⟩ →
      t.closed = false → SshSpec.rekeyDue (view m c t) = true → t.exchange = none →
      DrawFits (view m c t) ∧
        (ringList t.transport_ready).length < t.transport_ready.slots.val.length) :
    ∃ s', engine.Ssh.receive bi wi ai s x payload = ok s' ∧ Wf s' ∧ Keeps s s' ∧
      view m c s' = SshSpec.receive c (view m c s) ⟨msg m x, m.bytes payload⟩ := by
  obtain ⟨s1, h1, w1, k1, v1⟩ := receive_packet_spec bi wi ai m c s wf laws x payload fitsOutput
    fitsNotices room
  have laws1 : Laws bi wi ai m c s1.world := k1.world ▸ laws
  have due := rekey_due_spec bi wi ai m c s1
  unfold engine.Ssh.receive SshSpec.receive SshSpec.rekeyOnReceipt
  simp only [h1, bind_ok]
  rw [← v1]
  have closed : (view m c s1).closed = s1.closed := rfl
  have idle : (view m c s1).exchange.isNone = s1.exchange.isNone := by
    simp [view]
  cases hc : s1.closed with
  | true =>
    exact ⟨s1, by simp, w1, k1, by simp [closed, hc]⟩
  | false =>
  simp only [Bool.false_eq_true, ↓reduceIte, due, bind_ok, closed, hc, Bool.not_false,
    Bool.true_and]
  cases hd : SshSpec.rekeyDue (view m c s1) with
  | false => exact ⟨s1, by simp, w1, k1, by simp⟩
  | true =>
  simp only [↓reduceIte, idle]
  cases hx : s1.exchange with
  | some y => exact ⟨s1, by simp [core.option.Option.is_none], w1, k1, by simp⟩
  | none =>
    obtain ⟨draw, roomT⟩ := rekey s1 w1 k1 v1 hc hd hx
    obtain ⟨s', h, w, k, v⟩ := begin_exchange_spec bi wi ai m c s1 w1 laws1 draw roomT
    exact ⟨s', by simpa [core.option.Option.is_none] using h, w, k1.trans k, by simpa using v⟩

/-- Machine limits of a received packet (owner decision 1), on the spec
state, each asked only where the Rust computes with it: the draw of an
exchange a KEXINIT starts, the answer to a KEXDH_INIT that is not skipped,
the receive epoch of a NEWKEYS that is taken, the filtered text of an
always-display DEBUG that is not skipped (RFC 4251 section 9.2: the filter
may lengthen it), and the draw of an exchange the receive starts because
rekeying is due (RFC 4344 section 3.1). -/
structure ReceiveFits (c : SshSpec.Config) (a : SshSpec.State) (p : SshSpec.Received) : Prop where
  display : ∀ text lang, p.message = .debug true text lang →
    (∀ y, a.exchange = some y → y.skipNext = false) → Fits (c.codec.filterDisplay text)
  draw : ∀ k, p.message = .kexinit k → a.exchange = none → DrawFits a
  answer : ∀ e, p.message = .kexdhInit e → (∀ y, a.exchange = some y → y.skipNext = false) →
    Dh.AnswerFits c { a with receiveSequence := a.receiveSequence + 1 } e
  epoch : p.message = .newkeys → ∀ y keys, a.exchange = some y → y.skipNext = false →
    y.material = some keys → y.receivedNewkeys = false → y.replySent = true →
    a.receiveEpoch + 1 < 2 ^ 64
  rekey : (SshSpec.receivePacket c a p).closed = false →
    SshSpec.rekeyDue (SshSpec.receivePacket c a p) = true →
    (SshSpec.receivePacket c a p).exchange = none → DrawFits (SshSpec.receivePacket c a p)

/-- RFC 4344 section 3.1: when the receive starts a rekey, the transport
queue of the state before it holds no exchange packet and at most the
transport limit of others, by the reachable bounds of the state the step
reaches. -/
theorem receive_rekey_room {c : SshSpec.Config} {a : SshSpec.State} {p : SshSpec.Received}
    (reach : SshSpec.Capacity.Steps c (SshSpec.initial c) (SshSpec.receive c a p))
    (hc : (SshSpec.receivePacket c a p).closed = false)
    (hd : SshSpec.rekeyDue (SshSpec.receivePacket c a p) = true)
    (hx : (SshSpec.receivePacket c a p).exchange = none) :
    (SshSpec.receivePacket c a p).transportReady.length ≤ c.transportLimit := by
  have final : SshSpec.receive c a p = SshSpec.beginExchange c (SshSpec.receivePacket c a p) := by
    simp [SshSpec.receive, SshSpec.rekeyOnReceipt, hc, hd, hx]
  rw [final] at reach
  obtain ⟨hk, hr, hn, _, _⟩ := SshSpec.Memory.reachable_kex reach
  have bound := SshSpec.Memory.reachable_transport_bound reach
  unfold SshSpec.Memory.TransportBounded at bound
  rw [SshSpec.Memory.begin_nonKex] at bound
  generalize ht : SshSpec.receivePacket c a p = t at hk hr hn bound ⊢
  simp only [SshSpec.beginExchange, List.countP_append, SshSpec.Memory.owedKexinit,
    SshSpec.Memory.owedReply, SshSpec.Memory.owedNewkeys] at hk hr hn
  have k1 : [Ssh.Msg.kexinit (SshSpec.freshOffer c t)].countP SshSpec.Memory.isKexinit = 1 := rfl
  have k2 : [Ssh.Msg.kexinit (SshSpec.freshOffer c t)].countP SshSpec.Memory.isReply = 0 := rfl
  have k3 : [Ssh.Msg.kexinit (SshSpec.freshOffer c t)].countP SshSpec.Memory.isNewkeys = 0 := rfl
  have o1 : (if ({ own := SshSpec.freshOffer c t } : SshSpec.Exchange).ownSent = true then 0 else 1)
      = 1 := rfl
  have o2 : (if (({ own := SshSpec.freshOffer c t } : SshSpec.Exchange).material.isSome &&
      !({ own := SshSpec.freshOffer c t } : SshSpec.Exchange).replySent) = true then 1 else 0) = 0 :=
    rfl
  have o3 : (if (({ own := SshSpec.freshOffer c t } : SshSpec.Exchange).material.isSome &&
      !({ own := SshSpec.freshOffer c t } : SshSpec.Exchange).sentNewkeys) = true then 1 else 0) =
      0 := rfl
  rw [k1, o1] at hk
  rw [k2, o2] at hr
  rw [k3, o3] at hn
  have kex := SshSpec.Memory.count_kex t.transportReady
  have split := SshSpec.Memory.count_partition t.transportReady
  omega

/-- RFC 4253 sections 6.4, 7.1, 7.3, 9, 11: the receive input refines
`EngineStep.receive`, both ways. The Rust takes it exactly when the
connection is live, both identifications are exchanged and there is room
for an inbox entry and a notice (`SshSpec.receiveRoom`). -/
theorem receive_refines (bi : world.Bytes B) (wi : world.World W B N M)
    (ai : world.Accounts A B) (m : Model B N M A) (c : SshSpec.Config) (valid : c.Valid)
    (s : engine.Ssh B W A N M) (a : SshSpec.State) (r : Rel m c s a)
    (laws : Laws bi wi ai m c s.world) (x : types.Msg B N) (payload : B)
    (fits : ReceiveFits c a ⟨msg m x, m.bytes payload⟩) :
    StepRefines bi wi ai m c (.Receive x payload) (.receive ⟨msg m x, m.bytes payload⟩) s a := by
  have hv := r.view
  subst hv
  have wf := r.wf
  have ag := r.agrees
  have nrs := notice_room_spec bi wi ai c s wf ag
  have hlen : s.inbox.len.val = (ringList s.inbox).length := wf.inbox.1
  have refusal : ¬ (s.closed = false ∧ s.peer_identification.isSome = true ∧
      s.identification_sent = true ∧ (ringList s.inbox).length < c.inboxLimit ∧
      (ringList s.notices).length < c.noticeLimit) →
      ¬ ∃ t, SshSpec.EngineStep c (view m c s) (.receive ⟨msg m x, m.bytes payload⟩) t := by
    rintro no ⟨t, st⟩
    cases st with
    | receive _ live identified ours room =>
      apply no
      unfold SshSpec.receiveRoom at room
      simp only [view, List.length_map] at live identified ours room
      exact ⟨live, by simpa using identified, ours, room.1, room.2⟩
  by_cases hc : s.closed
  · exact not_taken (by simp [step.Ssh.step, step.Ssh.on_receive, hc])
      (refusal (fun h => by simp [hc] at h))
  have hcf : s.closed = false := by simpa using hc
  by_cases hp : s.peer_identification.isNone
  · exact not_taken (by simp [step.Ssh.step, step.Ssh.on_receive, hc, hp,
        core.option.Option.is_none])
      (refusal (fun h => by
        have h2 := h.2.1
        have hq : s.peer_identification = none := by simpa [Option.isNone_iff_eq_none] using hp
        rw [hq] at h2
        simp at h2))
  have hpn : s.peer_identification ≠ none := by simpa [Option.isNone_iff_eq_none] using hp
  by_cases hi : s.identification_sent
  swap
  · exact not_taken (by simp [step.Ssh.step, step.Ssh.on_receive, hc, hi])
      (refusal (fun h => hi h.2.2.1))
  have inboxCap : s.inbox.slots.val.length = c.inboxLimit := by
    rw [wf.caps.inbox, ag.inboxLimit]
  by_cases hin : (ringList s.inbox).length < c.inboxLimit
  swap
  · refine not_taken ?_ (refusal (fun h => hin h.2.2.2.1))
    have ge : ¬ s.inbox.len.val < s.settings.inbox_limit.val := by
      have := ag.inboxLimit
      omega
    simp [step.Ssh.step, step.Ssh.on_receive, hc, hpn, hi, ring.Ring.impl.len, ge]
  have lt : s.inbox.len.val < s.settings.inbox_limit.val := by
    have := ag.inboxLimit
    omega
  by_cases hn : (ringList s.notices).length < c.noticeLimit
  swap
  · refine not_taken ?_ (refusal (fun h => hn h.2.2.2.2))
    simp [step.Ssh.step, step.Ssh.on_receive, hc, hpn, hi, ring.Ring.impl.len, nrs, hn]
  -- Taken.
  have room0 := r.room hcf
  have st := SshSpec.Transition.step _ (.receive ⟨msg m x, m.bytes payload⟩) _ valid
    (SshSpec.EngineStep.receive (view m c s) ⟨msg m x, m.bytes payload⟩
      (by simpa [view] using hcf)
      (by simpa [view, Option.isSome_iff_ne_none] using hpn)
      (by simpa [view] using hi)
      (by unfold SshSpec.receiveRoom; simp only [view, List.length_map]; exact ⟨hin, hn⟩))
  have reach' : SshSpec.Capacity.Steps c (SshSpec.initial c)
      (SshSpec.receive c (view m c s) ⟨msg m x, m.bytes payload⟩) :=
    Relation.ReflTransGen.tail r.reach ⟨_, _, st⟩
  have answer : (∀ y, s.exchange = some y → y.skip_next = false) →
      ∀ ei, DispatchRoom bi wi ai m c (advanced s ei) x := by
    intro noSkip ei
    have noSkipA : ∀ y, (view m c s).exchange = some y → y.skipNext = false := by
      intro y hy
      cases hx : s.exchange with
      | none => simp [view, hx] at hy
      | some z =>
        simp only [view, hx, Option.map_some, Option.some.injEq] at hy
        rw [← hy]
        exact noSkip z hx
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have := room0.output; simp only [advanced]; omega
    · exact room0.notices
    · simp only [advanced]; omega
    · intro text lang hx
      subst hx
      exact fits.display (m.bytes text) (m.bytes lang) rfl noSkipA
    · intro k hk idle
      subst hk
      have idleA : (view m c s).exchange = none := by
        simp [view, advanced] at idle ⊢; exact idle
      refine ⟨?_, r.kexRoom idleA⟩
      rw [view_advanced]
      exact fits.draw (kex m k) rfl idleA
    · intro e he y n v ans
      have hy : (view m c s).exchange = some y := by
        have := ans.1; rw [view_advanced] at this; exact this
      exact r.dhRoom hy ans.2.2.1
    · intro e he
      subst he
      rw [view_advanced]
      exact fits.answer (m.num e) rfl noSkipA
    · intro he y keys hy hm hr hs
      subst he
      rw [view_advanced] at hy ⊢
      exact fits.epoch rfl y keys hy (noSkipA y hy) hm hr hs
  have rekey : ∀ t : engine.Ssh B W A N M, Wf t → Keeps s t →
      view m c t = SshSpec.receivePacket c (view m c s) ⟨msg m x, m.bytes payload⟩ →
      t.closed = false → SshSpec.rekeyDue (view m c t) = true → t.exchange = none →
      DrawFits (view m c t) ∧
        (ringList t.transport_ready).length < t.transport_ready.slots.val.length := by
    intro t wt kt vt tc td tx
    have bc : (SshSpec.receivePacket c (view m c s) ⟨msg m x, m.bytes payload⟩).closed = false := by
      rw [← vt]; exact tc
    have bd : SshSpec.rekeyDue (SshSpec.receivePacket c (view m c s) ⟨msg m x, m.bytes payload⟩) =
        true := by rw [← vt]; exact td
    have bx : (SshSpec.receivePacket c (view m c s) ⟨msg m x, m.bytes payload⟩).exchange = none := by
      rw [← vt]; simp [view, tx]
    refine ⟨by rw [vt]; exact fits.rekey bc bd bx, ?_⟩
    have le := receive_rekey_room reach' bc bd bx
    rw [← vt] at le
    simp only [view, List.length_map] at le
    have ct := wt.caps.transportReady
    rw [kt.settings] at ct
    have at' := ag.transportLimit
    omega
  obtain ⟨s', h, w, k, v⟩ := receive_spec bi wi ai m c s wf laws x payload
    (by have := room0.output; omega) room0.notices answer rekey
  have step_eq : step.Ssh.step bi wi ai s (.Receive x payload) = ok (some .None, s') := by
    simp [step.Ssh.step, step.Ssh.on_receive, hc, hpn, hi, ring.Ring.impl.len, lt, nrs, hn, h]
  refine taken r step_eq w k.settings k.world ?_
  rw [v]
  simpa [observation, SshSpec.observe] using st

end SshRefines

#print axioms SshRefines.receive_message_spec
#print axioms SshRefines.receive_packet_spec
#print axioms SshRefines.receive_spec
#print axioms SshRefines.receive_refines
