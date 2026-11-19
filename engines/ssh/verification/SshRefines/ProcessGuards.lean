import SshRefines.Process

/-! # The guards of a process step (RFC 4254 sections 4, 5.2, 5.4, 6.6)

Exact Boolean equalities between the Rust checks `on_process` makes and the
spec's: `buffer_full_spec` (= `SshSpec.bufferFull`), `request_full_spec`
(= `SshSpec.requestFull`) and `excess_head_spec` (= `excessHead`, the
premises of `EngineStep.excessError` as one Boolean, `excessHead_iff`). -/

open Aeneas Aeneas.Std Result
open fictionet_engine_ssh

namespace SshRefines

open RingProofs View SlabProofs

variable {B N M A W : Type}

/-- RFC 4254 section 5.2: the premises of `EngineStep.excessError` as one
Boolean: the oldest packet is data, admitted for the connection service
while it is active, for a known channel, and longer than that channel's
receive window. -/
def excessHead (s : SshSpec.State) : Bool :=
  match s.inbox with
  | p :: _ => p.serviceAllowed && SshSpec.connectionActive s && match p.packet.message with
    | .channelData id data | .channelExtendedData id _ data => match SshSpec.channel s id with
      | some ch => decide (ch.receiveWindow < data.length)
      | none => false
    | _ => false
  | [] => false

/-- `SshSpec.channel` finds a channel by its own number. -/
theorem channel_localId {s : SshSpec.State} {id : UInt32} {ch : SshSpec.Channel}
    (h : SshSpec.channel s id = some ch) : ch.localId = id := by
  unfold SshSpec.channel at h
  have := List.find?_some h
  simpa using this

/-- The channel `find_channel` returns, read from its slot: in the view
under its number, in the slab's list, with its rings of their setup sizes. -/
theorem found_channel {bi : world.Bytes B} {wi : world.World W B N M}
    {ai : world.Accounts A B} {m : Model B N M A} {c : SshSpec.Config}
    {s : engine.Ssh B W A N M} (wf : Wf s) (id : Std.U32) :
    ∃ r, engine.Ssh.find_channel bi wi ai s id = ok r ∧
      match r with
      | none => SshSpec.channel (view m c s) (u32 id) = none
      | some key => ∃ ch, ring.Slab.get s.channels key = ok (some ch) ∧
          s.channels.slots.val[key.val]? = some (some ch) ∧ ch.id = id ∧
          SshSpec.channel (view m c s) (u32 id) = some (channel m ch) ∧
          RingWf ch.buffered ∧ RingWf ch.requests_in ∧
          ch.buffered.slots.val.length = s.settings.buffer_limit.val := by
  obtain ⟨r, hr, hm⟩ := find_channel_spec (m := m) (c := c) (bi := bi) (wi := wi) (ai := ai)
    wf id
  refine ⟨r, hr, ?_⟩
  cases r with
  | none => exact hm
  | some key =>
    obtain ⟨hk, ch, held, hv⟩ := hm
    have hs : slotItem s.channels key.val = some ch := by unfold slotItem; rw [held]
    have mem : ch ∈ slabList s.channels := by
      obtain ⟨ks, h⟩ := wf.channels
      obtain ⟨k, hk, hk', e, x⟩ := slotItem_some h hs
      rw [slabList_of_holds h]
      exact x ▸ List.getElem_mem hk
    obtain ⟨rb, rin, _, lb, _⟩ := wf.channelRings ch mem
    have key : ch.id.val = key.val := wf.channelKeys _ _ held
    refine ⟨ch, by rw [SlabProofs.get_spec, hs], held, ?_, hv, rb, rin, lb⟩
    apply UScalar.eq_of_val_eq
    omega

/-- The length of a buffer, as the slice the world gives for it. -/
theorem slice_length {bi : world.Bytes B} {wi : world.World W B N M}
    {ai : world.Accounts A B} {m : Model B N M A} {c : SshSpec.Config} {w : W}
    (laws : Laws bi wi ai m c w) (data : B) :
    ∃ sl, bi.coreconvertAsRefSelfSliceU8Inst.as_ref data = ok sl ∧
      sl.val.length = (m.bytes data).length := by
  obtain ⟨sl, hsl, hv⟩ := laws.asRef data
  refine ⟨sl, hsl, ?_⟩
  rw [← hv]
  simp

/-- `buffer_full_for`: the data's channel would keep it (`appendsData`) and
already holds `bufferLimit` segments. -/
theorem buffer_full_for_spec (bi : world.Bytes B) (wi : world.World W B N M)
    (ai : world.Accounts A B) (m : Model B N M A) (c : SshSpec.Config)
    (s : engine.Ssh B W A N M) (wf : Wf s) (ag : Agrees s.settings c)
    (laws : Laws bi wi ai m c s.world) (id : Std.U32) (data : B) :
    connection.Ssh.buffer_full_for bi wi ai s id data =
      ok (match SshSpec.channel (view m c s) (u32 id) with
        | some ch => SshSpec.appendsData ch (m.bytes data) &&
            decide (c.bufferLimit ≤ ch.buffered.length)
        | none => false) := by
  obtain ⟨r, hr, hm⟩ := found_channel (bi := bi) (wi := wi) (ai := ai) (m := m) (c := c) wf id
  unfold connection.Ssh.buffer_full_for
  cases r with
  | none => simp [hr, hm]
  | some key =>
    obtain ⟨ch, hget, _, _, hv, rb, _, _⟩ := hm
    obtain ⟨sl, hsl, hlen⟩ := slice_length laws data
    have bl : (ringList ch.buffered).length = ch.buffered.len.val := rb.1.symm
    simp only [hr, hget, hsl, hv, bind_ok, lift, ring.Ring.impl.len]
    unfold SshSpec.appendsData
    simp only [channel, List.length_map, ag.bufferLimit]
    have own : (u32 ch.own_max).toNat = ch.own_max.val := u32_toNat' _
    have take : (!((m.bytes data).take ch.receive_window.val).isEmpty) =
        (decide (0 < (m.bytes data).length) && decide (0 < ch.receive_window.val)) := by
      cases h : (m.bytes data) with
      | nil => simp
      | cons x xs => cases hw : ch.receive_window.val <;> simp
    have d1 : decide (Slice.len sl ≤ UScalar.cast .Usize ch.own_max) =
        decide ((m.bytes data).length ≤ (u32 ch.own_max).toNat) := by
      rw [own, ← hlen]; simp only [decide_eq_decide, Slice.len]; scalar_tac
    have d2 : decide (0#usize < Slice.len sl) = decide (0 < (m.bytes data).length) := by
      rw [← hlen]; simp only [decide_eq_decide, Slice.len]; scalar_tac
    have d3 : decide (0#u32 < ch.receive_window) = decide (0 < ch.receive_window.val) := by
      simp only [decide_eq_decide]; scalar_tac
    have d4 : decide (s.settings.buffer_limit ≤ ch.buffered.len) =
        decide (s.settings.buffer_limit.val ≤ (ringList ch.buffered).length) := by
      rw [bl]; simp only [decide_eq_decide]; scalar_tac
    simp only [d1, d2, d3, d4, take]
    generalize decide (0 < (m.bytes data).length) = x2
    generalize decide (0 < ch.receive_window.val) = x3
    generalize decide (s.settings.buffer_limit.val ≤ (ringList ch.buffered).length) = x4
    cases ch.confirmed <;> cases ch.received_eof <;> cases ch.received_close <;>
      cases x2 <;> cases x3 <;> cases x4 <;>
      by_cases h1 : (m.bytes data).length ≤ (u32 ch.own_max).toNat <;> simp [h1]

/-- `past_window`: the data is longer than its channel's receive window. -/
theorem past_window_spec (bi : world.Bytes B) (wi : world.World W B N M)
    (ai : world.Accounts A B) (m : Model B N M A) (c : SshSpec.Config)
    (s : engine.Ssh B W A N M) (wf : Wf s)
    (laws : Laws bi wi ai m c s.world) (id : Std.U32) (data : B) :
    connection.Ssh.past_window bi wi ai s id data =
      ok (match SshSpec.channel (view m c s) (u32 id) with
        | some ch => decide (ch.receiveWindow < (m.bytes data).length)
        | none => false) := by
  obtain ⟨r, hr, hm⟩ := found_channel (bi := bi) (wi := wi) (ai := ai) (m := m) (c := c) wf id
  unfold connection.Ssh.past_window
  cases r with
  | none => simp [hr, hm]
  | some key =>
    obtain ⟨ch, hget, _, _, hv, _, _, _⟩ := hm
    obtain ⟨sl, hsl, hlen⟩ := slice_length laws data
    simp only [hr, hget, hsl, hv, bind_ok, lift, channel]
    congr 1
    simp only [Slice.len, ← hlen]
    scalar_tac

/-- `channel_requests_full`: a waiting request for a confirmed channel that
has neither received nor sent CLOSE, whose queue holds `requestLimit`. -/
theorem channel_requests_full_spec (bi : world.Bytes B) (wi : world.World W B N M)
    (ai : world.Accounts A B) (m : Model B N M A) (c : SshSpec.Config)
    (s : engine.Ssh B W A N M) (wf : Wf s) (ag : Agrees s.settings c)
    (id : Std.U32) (x : types.ChanReq B) :
    connection.Ssh.channel_requests_full bi wi ai s id x =
      ok (match SshSpec.channel (view m c s) (u32 id) with
        | some ch => !ch.receivedClose && ch.confirmed && !ch.closing &&
            !SshSpec.isNotice (chanReq m x) &&
            decide (0 < c.requestLimit ∧ c.requestLimit ≤ ((view m c s).requestsIn (u32 id)).length)
        | none => false) := by
  obtain ⟨r, hr, hm⟩ := found_channel (bi := bi) (wi := wi) (ai := ai) (m := m) (c := c) wf id
  unfold connection.Ssh.channel_requests_full
  cases r with
  | none => simp [hr, hm]
  | some key =>
    obtain ⟨ch, hget, held, hid, hv, _, rin, _⟩ := hm
    have reqs := requestsIn_held (m := m) (c := c) wf held
    rw [hid] at reqs
    have rl : (ringList ch.requests_in).length = ch.requests_in.len.val := rin.1.symm
    simp only [hr, hget, hv, bind_ok, is_notice_spec m x, ring.Ring.impl.len, reqs, channel,
      List.length_map, ag.requestLimit, rl]
    cases ch.received_close <;> cases ch.confirmed <;> cases ch.closing <;>
      cases SshSpec.isNotice (chanReq m x) <;> simp

/-- RFC 4254 sections 5.2, 6.6: `buffer_full` is `SshSpec.bufferFull` of the
view. -/
theorem buffer_full_spec (bi : world.Bytes B) (wi : world.World W B N M)
    (ai : world.Accounts A B) (m : Model B N M A) (c : SshSpec.Config)
    (s : engine.Ssh B W A N M) (wf : Wf s) (ag : Agrees s.settings c)
    (laws : Laws bi wi ai m c s.world) :
    connection.Ssh.buffer_full bi wi ai s = ok (SshSpec.bufferFull c (view m c s)) := by
  unfold connection.Ssh.buffer_full SshSpec.bufferFull
  have iv : (view m c s).inbox = (ringList s.inbox).map (inbound m) := rfl
  rw [front_spec s.inbox _ wf.inbox, iv]
  cases ringList s.inbox with
  | nil => simp
  | cons p tail =>
    rcases p with ⟨x, pay, sq, al⟩
    simp only [List.head?_cons, List.map_cons, inbound]
    cases al
    · simp
    · have cas := connection_active_spec bi wi ai m c s laws
      cases hca : SshSpec.connectionActive (view m c s)
      · simp [hca, cas]
      · cases x <;>
          simp [hca, cas, msg, buffer_full_for_spec bi wi ai m c s wf ag laws] <;>
          (split <;> simp_all)

/-- RFC 4254 sections 4, 5.4: `request_full` is `SshSpec.requestFull` of the
view. -/
theorem request_full_spec (bi : world.Bytes B) (wi : world.World W B N M)
    (ai : world.Accounts A B) (m : Model B N M A) (c : SshSpec.Config)
    (s : engine.Ssh B W A N M) (wf : Wf s) (ag : Agrees s.settings c)
    (laws : Laws bi wi ai m c s.world) :
    connection.Ssh.request_full bi wi ai s = ok (SshSpec.requestFull c (view m c s)) := by
  unfold connection.Ssh.request_full SshSpec.requestFull
  have iv : (view m c s).inbox = (ringList s.inbox).map (inbound m) := rfl
  have gv : (view m c s).globalIn.length = s.global_in.len.val := by
    simp only [view, List.length_map]; exact wf.globalIn.1.symm
  rw [front_spec s.inbox _ wf.inbox, iv]
  cases ringList s.inbox with
  | nil => simp
  | cons p tail =>
    rcases p with ⟨x, pay, sq, al⟩
    simp only [List.head?_cons, List.map_cons, inbound]
    cases al
    · simp
    · have cas := connection_active_spec bi wi ai m c s laws
      cases hca : SshSpec.connectionActive (view m c s)
      · simp [hca, cas]
      · cases x <;>
          simp [hca, cas, msg, channel_requests_full_spec bi wi ai m c s wf ag, ring.Ring.impl.len, gv,
            ag.globalLimit]
        all_goals (split <;> simp_all)

/-- RFC 4254 section 5.2: `excess_head` is `excessHead` of the view. -/
theorem excess_head_spec (bi : world.Bytes B) (wi : world.World W B N M)
    (ai : world.Accounts A B) (m : Model B N M A) (c : SshSpec.Config)
    (s : engine.Ssh B W A N M) (wf : Wf s) (laws : Laws bi wi ai m c s.world) :
    connection.Ssh.excess_head bi wi ai s = ok (excessHead (view m c s)) := by
  unfold connection.Ssh.excess_head excessHead
  have iv : (view m c s).inbox = (ringList s.inbox).map (inbound m) := rfl
  rw [front_spec s.inbox _ wf.inbox, iv]
  cases ringList s.inbox with
  | nil => simp
  | cons p tail =>
    rcases p with ⟨x, pay, sq, al⟩
    simp only [List.head?_cons, List.map_cons, inbound]
    cases al
    · simp
    · have cas := connection_active_spec bi wi ai m c s laws
      cases hca : SshSpec.connectionActive (view m c s)
      · simp [hca, cas]
      · cases x <;> simp [hca, cas, msg, past_window_spec bi wi ai m c s wf laws]

/-- `excessHead` holds exactly when `EngineStep.excessError` has its
premises on the oldest packet (liveness and `processEnabled` aside). -/
theorem excessHead_iff (s : SshSpec.State) :
    excessHead s = true ↔ ∃ p tail ch bytes kind, s.inbox = p :: tail ∧
      SshSpec.connectionActive s = true ∧ p.serviceAllowed = true ∧
      SshSpec.channel s ch.localId = some ch ∧
      p.packet.message = (match kind with
        | none => .channelData ch.localId bytes
        | some code => .channelExtendedData ch.localId code bytes) ∧
      ch.receiveWindow < bytes.length := by
  unfold excessHead
  constructor
  · intro h
    cases hi : s.inbox with
    | nil => simp [hi] at h
    | cons p tail =>
      rw [hi] at h
      simp only [Bool.and_eq_true] at h
      obtain ⟨⟨ha, hc⟩, hm⟩ := h
      cases hx : p.packet.message
      case channelData id data =>
        rw [hx] at hm; simp only at hm
        cases hch : SshSpec.channel s id with
        | none => rw [hch] at hm; simp at hm
        | some ch =>
          rw [hch] at hm
          have hid := channel_localId hch
          exact ⟨p, tail, ch, data, none, rfl, hc, ha, hid ▸ hch, by simp [hx, hid],
            by simpa using hm⟩
      case channelExtendedData id code data =>
        rw [hx] at hm; simp only at hm
        cases hch : SshSpec.channel s id with
        | none => rw [hch] at hm; simp at hm
        | some ch =>
          rw [hch] at hm
          have hid := channel_localId hch
          exact ⟨p, tail, ch, data, some code, rfl, hc, ha, hid ▸ hch, by simp [hx, hid],
            by simpa using hm⟩
      all_goals (rw [hx] at hm; simp at hm)
  · rintro ⟨p, tail, ch, bytes, kind, hi, hc, ha, hch, hx, w⟩
    rw [hi]
    simp only [ha, hc, Bool.true_and]
    cases kind <;> simp only at hx <;> rw [hx] <;> simp [hch, w]

end SshRefines
