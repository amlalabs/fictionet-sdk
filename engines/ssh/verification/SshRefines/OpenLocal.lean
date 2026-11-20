import SshRefines.Open
import SshRefines.Request
import SshRefines.Ordered

/-! # Local channel opens

`openLocal_refines` (RFC 4254 sections 5.1, 6.3.2, 7.2): the application
opens a channel. The engine takes the least free local number among one more
than the channels and opens it holds (`allocate_spec`, against
`SshSpec.allocate` and core's `Admission.firstFree`), checks that the kind
may be opened (`outgoing_open_allowed_spec`: a forwarded TCP open needs a
matching local listener, an X11 open an unspent grant of a local session),
spends that X11 grant (`spend_x11_spec`, `SshSpec.x11Grant`), reserves the
number with a pending open and queues SSH_MSG_CHANNEL_OPEN. Otherwise the
command is refused. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_ssh

namespace SshRefines

open RingProofs View SlabProofs

variable {B N M A W : Type}

theorem slab_len {T : Type} {o : ring.Slab T} (h : SlabWf o) : o.len.val = (slabList o).length := by
  obtain ⟨ks, hk⟩ := h
  exact hk.1

theorem slab_short {T : Type} {o : ring.Slab T} (h : SlabWf o) :
    (slabList o).length ≤ o.slots.val.length := by
  obtain ⟨ks, hk⟩ := h
  exact hk.2.2.1

/-- RFC 4254 section 5.1: `channel_room` is `SshSpec.channelRoom`. -/
theorem channel_room_spec (bi : world.Bytes B) (wi : world.World W B N M)
    (ai : world.Accounts A B) (m : Model B N M A) (c : SshSpec.Config)
    (s : engine.Ssh B W A N M) (wf : Wf s) (ag : Agrees s.settings c) :
    ∃ b, connection.Ssh.channel_room bi wi ai s = ok b ∧
      (b = true ↔ SshSpec.channelRoom c (view m c s)) := by
  have hc := slab_len wf.channels
  have ho := slab_len wf.openings
  have e : SshSpec.channelRoom c (view m c s) ↔
      s.channels.len.val + s.openings.len.val < s.settings.channel_limit.val := by
    simp only [SshSpec.channelRoom, view, List.length_map, hc, ho, ag.channelLimit]
  unfold connection.Ssh.channel_room
  simp only [ring.Slab.impl.len, bind_ok]
  by_cases full : s.settings.channel_limit.val ≤ s.channels.len.val
  · have hf : s.channels.len >= s.settings.channel_limit := by scalar_tac
    refine ⟨false, by simp only [hf, ↓reduceIte], ?_⟩
    rw [e]; simp only [Bool.false_eq_true, false_iff]; omega
  · have hf : ¬ s.channels.len >= s.settings.channel_limit := by scalar_tac
    obtain ⟨d, hd, hdv⟩ := ok_of_spec (Usize.sub_spec (x := s.settings.channel_limit)
      (y := s.channels.len) (by scalar_tac))
    refine ⟨decide (s.openings.len < d), by simp only [hf, ↓reduceIte, hd, bind_ok], ?_⟩
    rw [e, decide_eq_true_iff]
    constructor <;> intro <;> scalar_tac

/-- A search by number in a list read through `u32`. -/
theorem find_isSome_any {T : Type} (xs : List T) (f : T → UInt32) (id : Std.U32) :
    (xs.find? (fun x => f x == u32 id)).isSome = xs.any (fun x => (f x).toNat == id.val) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have e : (f x == u32 id) = ((f x).toNat == id.val) := by
      rw [← u32_toNat' id]
      apply Bool.eq_iff_iff.mpr
      simp only [beq_iff_eq, UInt32.toNat_inj]
    rw [List.find?_cons, List.any_cons, e]
    cases (f x).toNat == id.val <;> simp [ih]

/-- RFC 4254 section 5.1: `number_used id` is `SshSpec.channelTaken` of the
view at `id` (a u32 always fits). -/
theorem number_used_spec (bi : world.Bytes B) (wi : world.World W B N M)
    (ai : world.Accounts A B) (m : Model B N M A) (c : SshSpec.Config)
    (s : engine.Ssh B W A N M) (wf : Wf s) (id : Std.U32) :
    connection.Ssh.number_used bi wi ai s id = ok (SshSpec.channelTaken (view m c s) id.val) := by
  obtain ⟨r1, h1, v1⟩ := find_channel_spec (bi := bi) (wi := wi) (ai := ai) (m := m) (c := c) wf id
  obtain ⟨r2, h2, v2⟩ := find_opening_spec (bi := bi) (wi := wi) (ai := ai) (m := m) (c := c) wf id
  have fits : decide (id.val < 2 ^ 32) = true := by simp only [decide_eq_true_eq]; scalar_tac
  have chs := find_isSome_any (view m c s).channels (·.localId) id
  have ops := find_isSome_any (view m c s).openings (·.localId) id
  unfold connection.Ssh.number_used SshSpec.channelTaken
  simp only [h1, bind_ok]
  rw [fits, Bool.not_true, Bool.false_or, ← chs, ← ops]
  cases r1 with
  | some k =>
    obtain ⟨_, ch, _, hv⟩ := v1
    have : (view m c s).channels.find? (fun x => x.localId == u32 id) = some (channel m ch) := hv
    simp [core.option.Option.is_some, this]
  | none =>
    have : (view m c s).channels.find? (fun x => x.localId == u32 id) = none := v1
    simp only [core.option.Option.is_some, this, Option.isSome_none, Bool.false_or,
      Bool.false_eq_true, ↓reduceIte, h2, bind_ok]
    cases r2 with
    | some k =>
      obtain ⟨_, o, _, hv⟩ := v2
      simp [hv]
    | none => simp [v2]

theorem u32_eq_ofNat (x : Std.U32) : u32 x = UInt32.ofNat x.val := by
  apply UInt32.toNat_inj.mp
  have lt : x.val < 2 ^ 32 := by scalar_tac
  rw [u32_toNat', UInt32.toNat_ofNat_of_lt' (by simpa [UInt32.size] using lt)]

/-- The search loop of `allocate`: from `n` on, the first number not taken,
among those up to `count`. -/
theorem allocate_loop_spec (bi : world.Bytes B) (wi : world.World W B N M)
    (ai : world.Accounts A B) (m : Model B N M A) (c : SshSpec.Config)
    (s : engine.Ssh B W A N M) (wf : Wf s) (count : Std.U64) (small : count.val < 2 ^ 32) :
    ∀ (k : Nat) (n : Std.U64), count.val + 1 - n.val = k → n.val ≤ count.val + 1 →
      ∃ r, connection.Ssh.allocate_loop bi wi ai s.closed s.identification_sent s.send_sequence
          s.receive_sequence s.unaccounted s.send_epoch s.receive_epoch s.transmitted
          s.sent_under_keys s.receive_keys_at s.strict s.ext_info s.now s.key_since s.random_index s.output s.ready s.transport_ready
          s.inbox s.notices s.channels s.send_material s.receive_material s.exchange s.session_id s.peer_identification
          s.service s.auth s.openings s.local_forwards s.remote_forwards s.global_in s.global_out
          s.spare s.settings s.world s.accounts count n = ok r ∧
        r.map (·.val) = (List.range' n.val k).find? (fun j => !SshSpec.channelTaken (view m c s) j) := by
  intro k
  induction k with
  | zero =>
    intro n hk hn
    have stop : ¬ n <= count := by scalar_tac
    refine ⟨none, ?_, rfl⟩
    rw [connection.Ssh.allocate_loop]
    simp only [stop, ↓reduceIte]
  | succ k ih =>
    intro n hk hn
    have go : n <= count := by scalar_tac
    have cons : List.range' n.val (k + 1) = n.val :: List.range' (n.val + 1) k := rfl
    obtain ⟨n1, hn1, hn1v⟩ := ok_of_spec (U64.add_spec (x := n) (y := 1#u64) (by scalar_tac))
    have one : (1#u64).val = 1 := rfl
    rw [one] at hn1v
    obtain ⟨r, hr, hrv⟩ := ih n1 (by omega) (by omega)
    have maxv : (UScalar.cast .U64 core.num.U32.MAX).val = 4294967295 := by
      simp [core.num.U32.MAX, U32.rMax]
    rw [connection.Ssh.allocate_loop]
    simp only [go, ↓reduceIte, lift, bind_ok]
    by_cases wide : n.val ≤ 4294967295
    · have nar : n <= UScalar.cast .U64 core.num.U32.MAX := by scalar_tac
      have idv : (UScalar.cast .U32 n).val = n.val :=
        UScalar.cast_val_mod_pow_of_inBounds_eq .U32 n (by simp; omega)
      have used := number_used_spec bi wi ai m c s wf (UScalar.cast .U32 n)
      rw [idv] at used
      simp only [nar, ↓reduceIte]
      rw [used]
      rw [cons, List.find?_cons]
      cases ht : SshSpec.channelTaken (view m c s) n.val
      · simp [idv]
      · simp only [↓reduceIte, hn1, bind_ok, Bool.not_true]
        exact ⟨r, hr, by rw [hrv, hn1v]⟩
    · have nar : ¬ n <= UScalar.cast .U64 core.num.U32.MAX := by scalar_tac
      have ht : SshSpec.channelTaken (view m c s) n.val = true := by
        simp only [SshSpec.channelTaken, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
        left; left; omega
      simp only [nar, ↓reduceIte, hn1, bind_ok]
      rw [cons, List.find?_cons, ht]
      exact ⟨r, hr, by rw [hrv, hn1v]; rfl⟩

/-- RFC 4254 sections 5.1, 5.3: `allocate` is `SshSpec.allocate` of the
view. -/
theorem allocate_spec (bi : world.Bytes B) (wi : world.World W B N M)
    (ai : world.Accounts A B) (m : Model B N M A) (c : SshSpec.Config)
    (s : engine.Ssh B W A N M) (wf : Wf s) (lim : Limits s.settings) :
    ∃ r, connection.Ssh.allocate bi wi ai s = ok r ∧ r.map u32 = SshSpec.allocate (view m c s) := by
  have hc := slab_len wf.channels
  have ho := slab_len wf.openings
  have sc := slab_short wf.channels
  have so := slab_short wf.openings
  have l1 := wf.channelSlots
  have l2 := wf.openingSlots
  have l3 := lim.channel
  have c1 : (UScalar.cast .U64 s.channels.len).val = s.channels.len.val :=
    UScalar.cast_val_mod_pow_of_inBounds_eq .U64 s.channels.len (by simp; omega)
  have c2 : (UScalar.cast .U64 s.openings.len).val = s.openings.len.val :=
    UScalar.cast_val_mod_pow_of_inBounds_eq .U64 s.openings.len (by simp; omega)
  obtain ⟨cnt, hcnt, hcntv⟩ := ok_of_spec (U64.add_spec (x := UScalar.cast .U64 s.channels.len)
    (y := UScalar.cast .U64 s.openings.len) (by rw [c1, c2]; scalar_tac))
  have cv : cnt.val = s.channels.len.val + s.openings.len.val := by rw [hcntv, c1, c2]
  obtain ⟨r, hr, hrv⟩ := allocate_loop_spec bi wi ai m c s wf cnt (by omega) (cnt.val + 1) 0#u64
    (by simp) (by simp)
  refine ⟨r, ?_, ?_⟩
  · unfold connection.Ssh.allocate
    simp only [ring.Slab.impl.len, lift, bind_ok, hcnt]
    exact hr
  · have e : r.map u32 = (r.map (·.val)).map UInt32.ofNat := by
      cases r <;> simp [u32_eq_ofNat]
    rw [e, hrv, SshSpec.allocate, Admission.firstFree, List.range_eq_range']
    simp only [view, List.length_map, ← hc, ← ho, ← cv]
    rfl

/-! ## The X11 grant -/

/-- RFC 4254 section 6.3: the test of `SshSpec.x11Grant`, a session of the
given side, open, with an X11 forwarding not yet spent. -/
def x11Pred (ls : Bool) (ch : SshSpec.Channel) : Bool :=
  ch.kind == .session && ch.localSession == ls && !ch.closing && !ch.receivedClose &&
    ch.x11.isSome && !(ch.x11 == some true && ch.x11Used)

theorem x11Grant_eq (a : SshSpec.State) (ls : Bool) :
    SshSpec.x11Grant a ls = a.channels.find? (x11Pred ls) := rfl

/-- `x11_grant_at key` is the grant test of the channel in slot `key`. -/
theorem x11_grant_at_spec (bi : world.Bytes B) (wi : world.World W B N M)
    (ai : world.Accounts A B) (m : Model B N M A) (s : engine.Ssh B W A N M) (key : Usize)
    (ls : Bool) :
    connection.Ssh.x11_grant_at bi wi ai s key ls =
      ok ((slotItem s.channels key.val).elim false (fun ch => x11Pred ls (channel m ch))) := by
  unfold connection.Ssh.x11_grant_at
  rw [SlabProofs.get_spec]
  cases slotItem s.channels key.val with
  | none => simp
  | some ch =>
    have side : decide (ch.local_session = ls) = (ch.local_session == ls) := by
      cases ch.local_session <;> cases ls <;> rfl
    simp only [bind_ok, is_session_spec m, Option.elim]
    cases hx : ch.x11 with
    | none => simp [x11Pred, channel, hx, side]
    | some single => cases single <;> simp [x11Pred, channel, hx, side]

/-- The search loop of `x11_grant`: from place `pos` of the order on, the key
of the first channel that passes the grant test. -/
theorem x11_grant_loop_spec (bi : world.Bytes B) (wi : world.World W B N M)
    (ai : world.Accounts A B) (m : Model B N M A) (s : engine.Ssh B W A N M)
    {ks : List Nat} {xs : List (engine.Channel B)} (h : SlabHolds s.channels ks xs) (ls : Bool) :
    ∀ (k : Nat) (pos : Usize), xs.length - pos.val = k → pos.val ≤ xs.length →
      ∃ r, connection.Ssh.x11_grant_loop bi wi ai s ls pos = ok r ∧
        match (xs.drop pos.val).find? (fun ch => x11Pred ls (channel m ch)) with
        | none => r = none
        | some ch => ∃ key, r = some key ∧ s.channels.slots.val[key.val]? = some (some ch) := by
  intro k
  induction k with
  | zero =>
    intro pos hk hp
    have stop : ¬ pos < s.channels.len := by have := h.1; scalar_tac
    refine ⟨none, ?_, ?_⟩
    · rw [connection.Ssh.x11_grant_loop]
      simp only [ring.Slab.impl.len, bind_ok, stop, ↓reduceIte]
    · rw [List.drop_eq_nil_of_le (by omega)]
      rfl
  | succ k ih =>
    intro pos hk hp
    have hpx : pos.val < xs.length := by omega
    have hpk : pos.val < ks.length := by rw [h.2.1]; exact hpx
    have go : pos < s.channels.len := by have := h.1; scalar_tac
    obtain ⟨kr, hkr, hkrv⟩ := key_at_spec h pos
    rw [List.getElem?_eq_getElem hpk] at hkrv
    obtain ⟨key, rfl, hkey⟩ : ∃ key, kr = some key ∧ key.val = ks[pos.val] := by
      cases kr with
      | none => simp at hkrv
      | some key => exact ⟨key, rfl, by simpa using hkrv⟩
    have slot := slotItem_at h pos.val hpx hpk
    rw [← hkey] at slot
    have at_ := x11_grant_at_spec bi wi ai m s key ls
    rw [slot] at at_
    have cap := h.2.2.1
    have vcap := s.channels.slots.property
    obtain ⟨p1, hp1, hp1v⟩ := ok_of_spec (Usize.add_spec (x := pos) (y := 1#usize) (by scalar_tac))
    have one : (1#usize).val = 1 := rfl
    rw [one] at hp1v
    have split : xs.drop pos.val = xs[pos.val] :: xs.drop (pos.val + 1) :=
      List.drop_eq_getElem_cons hpx
    rw [connection.Ssh.x11_grant_loop]
    simp only [ring.Slab.impl.len, bind_ok, go, ↓reduceIte, hkr, at_, Option.elim]
    rw [split, List.find?_cons]
    cases hpred : x11Pred ls (channel m xs[pos.val])
    · simp only [Bool.false_eq_true, ↓reduceIte, hp1, bind_ok]
      obtain ⟨r, hr, hrv⟩ := ih p1 (by omega) (by omega)
      rw [hp1v] at hrv
      exact ⟨r, hr, hrv⟩
    · simp only [↓reduceIte]
      refine ⟨some key, rfl, key, rfl, ?_⟩
      rw [hkey]
      exact (h.2.2.2.2.2.1 pos.val hpx hpk).2

/-- RFC 4254 section 6.3: `x11_grant` finds the channel `SshSpec.x11Grant`
finds, at its key. -/
theorem x11_grant_spec (bi : world.Bytes B) (wi : world.World W B N M)
    (ai : world.Accounts A B) (m : Model B N M A) (c : SshSpec.Config)
    (s : engine.Ssh B W A N M) (wf : Wf s) (ls : Bool) :
    ∃ r, connection.Ssh.x11_grant bi wi ai s ls = ok r ∧
      match SshSpec.x11Grant (view m c s) ls with
      | none => r = none
      | some g => ∃ key ch, r = some key ∧ s.channels.slots.val[key.val]? = some (some ch) ∧
          g = channel m ch := by
  obtain ⟨ks, h⟩ := wf.channels
  obtain ⟨r, hr, hrv⟩ := x11_grant_loop_spec bi wi ai m s h ls _ 0#usize rfl (by simp)
  refine ⟨r, hr, ?_⟩
  have z : (0#usize : Usize).val = 0 := rfl
  rw [z, List.drop_zero] at hrv
  have e : SshSpec.x11Grant (view m c s) ls =
      ((slabList s.channels).find? (fun ch => x11Pred ls (channel m ch))).map (channel m) := by
    rw [x11Grant_eq]
    simp only [view, List.find?_map]
    rfl
  rw [e]
  cases hf : (slabList s.channels).find? (fun ch => x11Pred ls (channel m ch)) with
  | none => rw [hf] at hrv; exact hrv
  | some ch =>
    rw [hf] at hrv
    obtain ⟨key, rfl, held⟩ := hrv
    exact ⟨key, ch, rfl, held, rfl⟩

/-- RFC 4254 section 6.3: the spec state after an X11 open of the given side
spends the first unspent grant (`SshSpec.openLocal`, `receiveOpen`). -/
def spent (a : SshSpec.State) (kind : Ssh.ChanType) (ls : Bool) : SshSpec.State :=
  match kind, SshSpec.x11Grant a ls with
  | .x11 .., some ch => SshSpec.putChannel a { ch with x11Used := true }
  | _, _ => a

/-- `spend_x11` changes only the channels, and its view is `spent`. -/
theorem spend_x11_spec (bi : world.Bytes B) (wi : world.World W B N M)
    (ai : world.Accounts A B) (m : Model B N M A) (c : SshSpec.Config)
    (s : engine.Ssh B W A N M) (wf : Wf s) (kind : types.ChanType B) (ls : Bool) :
    ∃ chs, connection.Ssh.spend_x11 bi wi ai s kind ls = ok { s with channels := chs } ∧
      Wf { s with channels := chs } ∧
      view m c { s with channels := chs } = spent (view m c s) (chanType m kind) ls := by
  cases kind
  case X11 address port =>
    obtain ⟨r, hr, hrv⟩ := x11_grant_spec bi wi ai m c s wf ls
    unfold connection.Ssh.spend_x11
    cases hg : SshSpec.x11Grant (view m c s) ls with
    | none =>
      rw [hg] at hrv
      subst hrv
      refine ⟨s.channels, ?_, wf, ?_⟩
      · simp [hr, engine.Ssh.channel_at]
      · simp [spent, chanType, hg]
    | some g =>
      rw [hg] at hrv
      obtain ⟨key, ch, rfl, held, rfl⟩ := hrv
      have hs : slotItem s.channels key.val = some ch := by unfold slotItem; rw [held]
      obtain ⟨back, hget, hback⟩ := get_mut_spec s.channels key
      rw [hs] at hget
      obtain ⟨bslots, border, blen⟩ := hback ch hs { ch with x11_used := true }
      have w : Written s.channels (back (some { ch with x11_used := true })) key.val
          { ch with x11_used := true } := ⟨bslots, border, blen⟩
      have wfw := Wf.written (ch' := { ch with x11_used := true }) wf held rfl rfl rfl rfl w
      have put := put_channel_view (m := m) (c := c) (ch' := { ch with x11_used := true }) wf held
        rfl rfl rfl w
      refine ⟨back (some { ch with x11_used := true }), ?_, wfw, ?_⟩
      · simp [hr, engine.Ssh.channel_at, hget]
      · rw [put]
        simp only [spent, chanType, hg]
        rfl
  all_goals
    refine ⟨s.channels, ?_, wf, ?_⟩
    · simp [connection.Ssh.spend_x11]
    · simp [spent, chanType]

/-! ## Which kinds may be opened -/

theorem u32_beq (x y : Std.U32) : (u32 x == u32 y) = decide (x = y) := by
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, decide_eq_true_eq]
  exact ⟨fun e => UScalar.eq_of_val_eq (u32_inj e), fun e => e ▸ rfl⟩

/-- The search loop of `outgoing_open_allowed` for a forwarded TCP open:
whether a local listener from place `pos` on has the port and matches the
address. -/
theorem outgoing_loop_spec (bi : world.Bytes B) (wi : world.World W B N M)
    (ai : world.Accounts A B) (m : Model B N M A) (c : SshSpec.Config)
    (s : engine.Ssh B W A N M) (laws : Laws bi wi ai m c s.world)
    {fs : List (world.Forward B)} (h : OrdHolds s.local_forwards fs) (addr : B) (port : Std.U32) :
    ∀ (k : Nat) (pos : Usize), fs.length - pos.val = k → pos.val ≤ fs.length →
      step.Ssh.outgoing_open_allowed_loop wi s addr port pos =
        ok ((fs.drop pos.val).any (fun f => (forward m f).port == u32 port &&
          c.listenerMatches (Ssh.bindScope (forward m f).address) (m.bytes addr))) := by
  intro k
  induction k with
  | zero =>
    intro pos hk hp
    have stop : ¬ pos < s.local_forwards.len := by have := h.1; scalar_tac
    rw [step.Ssh.outgoing_open_allowed_loop, List.drop_eq_nil_of_le (by omega)]
    simp only [ring.Ordered.impl.len, bind_ok, stop, ↓reduceIte, List.any_nil]
  | succ k ih =>
    intro pos hk hp
    have hpx : pos.val < fs.length := by omega
    have go : pos < s.local_forwards.len := by have := h.1; scalar_tac
    have cap := h.2.1
    have vcap := s.local_forwards.slots.property
    obtain ⟨p1, hp1, hp1v⟩ := ok_of_spec (Usize.add_spec (x := pos) (y := 1#usize) (by scalar_tac))
    have one : (1#usize).val = 1 := rfl
    rw [one] at hp1v
    have rest := ih p1 (by omega) (by omega)
    rw [hp1v] at rest
    have split : fs.drop pos.val = fs[pos.val] :: fs.drop (pos.val + 1) :=
      List.drop_eq_getElem_cons hpx
    rw [step.Ssh.outgoing_open_allowed_loop, split, List.any_cons]
    simp only [ring.Ordered.impl.len, bind_ok, go, ↓reduceIte, OrderedProofs.get_spec h,
      List.getElem?_eq_getElem hpx, forward, u32_beq]
    by_cases hport : fs[pos.val].port = port
    · simp only [hport, ↓reduceIte, laws.listenerMatches, bind_ok, decide_true, Bool.true_and]
      cases c.listenerMatches (Ssh.bindScope (m.bytes fs[pos.val].address)) (m.bytes addr)
      · simp only [Bool.false_eq_true, ↓reduceIte, hp1, bind_ok, Bool.false_or]
        rw [rest]
        simp [forward, u32_beq]
      · simp
    · simp only [hport, ↓reduceIte, hp1, bind_ok, decide_false, Bool.false_and, Bool.false_or]
      rw [rest]
      simp [forward, u32_beq]

/-- RFC 4254 sections 6.3.2, 7.2: `outgoing_open_allowed` is
`SshSpec.outgoingOpenAllowed` of the view. -/
theorem outgoing_open_allowed_spec (bi : world.Bytes B) (wi : world.World W B N M)
    (ai : world.Accounts A B) (m : Model B N M A) (c : SshSpec.Config)
    (s : engine.Ssh B W A N M) (wf : Wf s) (laws : Laws bi wi ai m c s.world)
    (kind : types.ChanType B) :
    step.Ssh.outgoing_open_allowed bi wi ai s kind =
      ok (SshSpec.outgoingOpenAllowed c (view m c s) (chanType m kind)) := by
  cases kind
  case X11 address port =>
    obtain ⟨r, hr, hrv⟩ := x11_grant_spec bi wi ai m c s wf false
    simp only [step.Ssh.outgoing_open_allowed, hr, bind_ok, chanType, SshSpec.outgoingOpenAllowed]
    cases hg : SshSpec.x11Grant (view m c s) false with
    | none => rw [hg] at hrv; subst hrv; rfl
    | some g =>
      rw [hg] at hrv
      obtain ⟨key, ch, rfl, _, _⟩ := hrv
      rfl
  case ForwardedTcpip a p oa op =>
    have h := wf.localForwards
    have loop := outgoing_loop_spec bi wi ai m c s laws h a p _ 0#usize rfl (by simp)
    have z : (0#usize : Usize).val = 0 := rfl
    rw [z, List.drop_zero] at loop
    simp only [step.Ssh.outgoing_open_allowed, loop, chanType, SshSpec.outgoingOpenAllowed, view,
      List.any_map]
    rfl
  all_goals rfl

/-! ## The command -/

theorem chanType_clone {bi : world.Bytes B} {wi : world.World W B N M} {ai : world.Accounts A B}
    {m : Model B N M A} {c : SshSpec.Config} {w : W} (laws : Laws bi wi ai m c w)
    (k : types.ChanType B) :
    types.ChanType.Insts.CoreCloneClone.clone bi.corecloneCloneInst k = ok k := by
  have cl := laws.cloneBytes
  cases k <;> simp [types.ChanType.Insts.CoreCloneClone.clone, cl, core.clone.impls.CloneU32.clone,
    lift]

/-- Spending a grant changes only channels, and keeps their numbers. -/
theorem spent_rest (a : SshSpec.State) (k : Ssh.ChanType) (ls : Bool) :
    (spent a k ls).openings = a.openings ∧ (spent a k ls).ready = a.ready ∧
      ∀ x ∈ (spent a k ls).channels, ∃ y ∈ a.channels, x.localId = y.localId := by
  unfold spent
  split
  · refine ⟨rfl, rfl, fun x mem => ?_⟩
    simp only [SshSpec.putChannel, List.mem_map] at mem
    obtain ⟨y, hy, rfl⟩ := mem
    refine ⟨y, hy, ?_⟩
    split <;> simp_all
  · exact ⟨rfl, rfl, fun x mem => ⟨x, mem, rfl⟩⟩

/-- RFC 4254 sections 5.1, 6.3.2, 7.2: `openLocal` reserves the least free
local number with a pending open and queues SSH_MSG_CHANNEL_OPEN. -/
theorem openLocal_refines (bi : world.Bytes B) (wi : world.World W B N M)
    (ai : world.Accounts A B) (m : Model B N M A) (c : SshSpec.Config) (valid : c.Valid)
    (s : engine.Ssh B W A N M) (a : SshSpec.State) (r : Rel m c s a)
    (laws : Laws bi wi ai m c s.world) (kind : types.ChanType B) :
    StepRefines bi wi ai m c (.OpenLocal kind) (.openLocal (chanType m kind)) s a := by
  have hv := r.view
  subst hv
  have wf := r.wf
  have ag := r.agrees
  have user : (view m c s).auth.user = m.bytes s.auth.user := rfl
  have no : (s.closed = true ∨ ¬ (ringList s.ready).length < c.readyLimit ∨
      SshSpec.connectionActive (view m c s) = false ∨ ¬ SshSpec.channelRoom c (view m c s) ∨
      SshSpec.allocate (view m c s) = none ∨
      SshSpec.outgoingOpenAllowed c (view m c s) (chanType m kind) = false ∨
      c.authorizeOpen (m.bytes s.auth.user) (chanType m kind) = false ∨
      (∀ id, SshSpec.allocate (view m c s) = some id →
        (c.codec.messageSendValid (.channelOpen id c.receiveWindow c.receiveMaxPacket
          (chanType m kind)) && c.codec.sendFits (view m c s).sendMaterial
          (.channelOpen id c.receiveWindow c.receiveMaxPacket (chanType m kind))) = false)) →
      ¬ ∃ t, SshSpec.EngineStep c (view m c s) (.openLocal (chanType m kind)) t := by
    rintro h ⟨t, st⟩
    generalize hi : SshSpec.Input.openLocal (chanType m kind) = i at st
    cases st <;> try (exfalso; simp at hi; done)
    case openLocal kind' id live room service channels number permitted authorized sendValid fits =>
      simp only [SshSpec.Input.openLocal.injEq] at hi
      subst hi
      rcases h with h | h | h | h | h | h | h | h
      · simp only [view] at live; rw [h] at live; cases live
      · simp only [SshSpec.readyRoom, view, List.length_map] at room; exact h room
      · rw [h] at service; cases service
      · exact h channels
      · rw [h] at number; cases number
      · rw [h] at permitted; cases permitted
      · rw [user, h] at authorized; cases authorized
      · have := h id number
        rw [sendValid, fits] at this
        cases this
  by_cases hc : s.closed
  · exact refused valid r (by simp [step.Ssh.step, step.Ssh.on_open_local, hc]) rfl
      (no (Or.inl hc))
  have room_eq := ready_room_spec bi wi ai c s wf ag
  by_cases room : (ringList s.ready).length < c.readyLimit
  case neg =>
    exact refused valid r (by simp [step.Ssh.step, step.Ssh.on_open_local, hc, room_eq, room])
      rfl (no (Or.inr (Or.inl room)))
  have act := connection_active_spec bi wi ai m c s laws
  cases hact : SshSpec.connectionActive (view m c s)
  case false =>
    exact refused valid r (by simp [step.Ssh.step, step.Ssh.on_open_local, hc, room_eq, room,
      act, hact]) rfl (no (Or.inr (Or.inr (Or.inl hact))))
  obtain ⟨cr, hcr, hcrv⟩ := channel_room_spec bi wi ai m c s wf ag
  cases hcrb : cr
  case false =>
    have nr : ¬ SshSpec.channelRoom c (view m c s) := by rw [← hcrv, hcrb]; simp
    exact refused valid r (by simp [step.Ssh.step, step.Ssh.on_open_local, hc, room_eq, room,
      act, hact, hcr, hcrb]) rfl (no (Or.inr (Or.inr (Or.inr (Or.inl nr)))))
  have chroom : SshSpec.channelRoom c (view m c s) := hcrv.mp hcrb
  obtain ⟨al, hal, halv⟩ := allocate_spec bi wi ai m c s wf r.limits
  cases al with
  | none =>
    have nn : SshSpec.allocate (view m c s) = none := by rw [← halv]; rfl
    exact refused valid r (by simp [step.Ssh.step, step.Ssh.on_open_local, hc, room_eq, room,
      act, hact, hcr, hcrb, hal]) rfl (no (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl nn))))))
  | some id =>
  have hid : SshSpec.allocate (view m c s) = some (u32 id) := by rw [← halv]; rfl
  have oa := outgoing_open_allowed_spec bi wi ai m c s wf laws kind
  cases hoa : SshSpec.outgoingOpenAllowed c (view m c s) (chanType m kind)
  case false =>
    exact refused valid r (by simp [step.Ssh.step, step.Ssh.on_open_local, hc, room_eq, room,
      act, hact, hcr, hcrb, hal, oa, hoa]) rfl
      (no (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hoa)))))))
  have ao := laws.authorizeOpen s.auth.user kind
  cases hao : c.authorizeOpen (m.bytes s.auth.user) (chanType m kind)
  case false =>
    exact refused valid r (by simp [step.Ssh.step, step.Ssh.on_open_local, hc, room_eq, room,
      act, hact, hcr, hcrb, hal, oa, hoa, ao, hao]) rfl
      (no (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hao))))))))
  let x : types.Msg B N :=
    .ChannelOpen id s.settings.receive_window s.settings.receive_max_packet kind
  have hx : msg m x = .channelOpen (u32 id) c.receiveWindow c.receiveMaxPacket (chanType m kind) := by
    simp [x, msg, ag.receiveWindow, ag.receiveMaxPacket]
  have sd := sendable_spec bi wi ai m c s laws x
  cases hsd : (c.codec.messageSendValid (msg m x) &&
      c.codec.sendFits (view m c s).sendMaterial (msg m x))
  case false =>
    have nf : ∀ id', SshSpec.allocate (view m c s) = some id' →
        (c.codec.messageSendValid (.channelOpen id' c.receiveWindow c.receiveMaxPacket
          (chanType m kind)) && c.codec.sendFits (view m c s).sendMaterial
          (.channelOpen id' c.receiveWindow c.receiveMaxPacket (chanType m kind))) = false := by
      intro id' h'
      rw [hid] at h'
      cases h'
      rw [← hx]
      exact hsd
    exact refused valid r (by simp [step.Ssh.step, step.Ssh.on_open_local, hc, room_eq, room,
      act, hact, hcr, hcrb, hal, oa, hoa, ao, hao, x, sd, hsd]) rfl
      (no (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr nf))))))))
  -- Taken: the number is free and below the channel limit.
  obtain ⟨chFree, opFree⟩ := SshSpec.allocate_free hid
  obtain ⟨n, hn, hnid⟩ := Option.map_eq_some_iff.mp hid
  obtain ⟨untaken, nle⟩ := Admission.firstFree_free hn
  have nfits : n < 2 ^ 32 := by
    simp only [SshSpec.channelTaken, Bool.or_eq_false_iff, Bool.not_eq_false',
      decide_eq_true_eq] at untaken
    exact untaken.1.1
  have idn : id.val = n := by
    rw [← u32_toNat' id, ← hnid, UInt32.toNat_ofNat_of_lt' (by simpa [UInt32.size] using nfits)]
  have hcl := slab_len wf.channels
  have hol := slab_len wf.openings
  have below : id.val < s.settings.channel_limit.val := by
    have := chroom
    simp only [SshSpec.channelRoom, view, List.length_map] at this nle
    rw [← ag.channelLimit]; omega
  obtain ⟨oks, hoks⟩ := wf.openings
  have oown := own_of_keys hoks (·.id) wf.openingKeys
  have free : id.val ∉ oks := by
    intro mem
    obtain ⟨j, hj', hjk⟩ := List.getElem_of_mem mem
    have hj : j < (slabList s.openings).length := by rw [← hoks.2.1]; exact hj'
    have oid := oown j hj hj'
    rw [hjk] at oid
    apply opFree (opening m (slabList s.openings)[j])
      (List.mem_map.mpr ⟨_, List.getElem_mem hj, rfl⟩)
    simp only [opening]
    rw [UScalar.eq_of_val_eq oid]
  have inside : id.val < s.openings.slots.val.length := by rw [wf.openingSlots]; exact below
  have roomO : (slabList s.openings).length < s.openings.order.val.length := by
    rw [hoks.2.2.2.1, wf.openingSlots]
    have := chroom
    simp only [SshSpec.channelRoom, view, List.length_map] at this
    rw [← ag.channelLimit]; omega
  let o0 : engine.Opening B :=
    { id := id, peer := none, window := s.settings.receive_window,
      max_packet := s.settings.receive_max_packet, kind := kind, sent := false }
  obtain ⟨o', hins, hheldO, oslots, _⟩ := insert_spec hoks (UScalar.cast .Usize id) o0
    roomO (by rw [cast_usize_val]; exact inside) (by rw [cast_usize_val]; exact free)
  rw [cast_usize_val] at hheldO
  have olist : slabList o' = slabList s.openings ++ [o0] := slabList_of_holds hheldO
  -- The grant, then the queue.
  obtain ⟨chs, hsp, wfsp, vsp⟩ := spend_x11_spec bi wi ai m c s wf kind false
  have fits : (ringList s.ready).length < s.ready.slots.val.length := by
    have := wf.caps.ready; rw [← ag.readyLimit] at this; omega
  obtain ⟨r', hpush, hheld, hlen⟩ := push_spec s.ready (ringList s.ready) wf.ready x fits
  have oOwn : ∀ j (hj : j < (slabList s.openings ++ [o0]).length)
      (hj' : j < (oks ++ [id.val]).length),
      ((slabList s.openings ++ [o0])[j].id).val = (oks ++ [id.val])[j] := by
    intro j hj hj'
    have lens := hoks.2.1
    by_cases old : j < (slabList s.openings).length
    · rw [List.getElem_append_left old, List.getElem_append_left (by omega)]
      exact oown j old (by omega)
    · simp only [List.length_append, List.length_singleton] at hj hj'
      have last : j = (slabList s.openings).length := by omega
      subst last
      rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
      simp only [Nat.sub_self, List.getElem_cons_zero, lens]
      rfl
  have chIds : ∀ ch ∈ slabList chs, ch.id ≠ id := by
    intro ch mem same
    have inView : channel m ch ∈ (view m c { s with channels := chs }).channels :=
      List.mem_map.mpr ⟨ch, mem, rfl⟩
    rw [vsp] at inView
    obtain ⟨y, hy, ey⟩ := (spent_rest _ _ _).2.2 _ inView
    apply chFree y hy
    rw [← ey]
    simp only [channel, same]
  have wf' : Wf { s with channels := chs, ready := r', openings := o' } :=
    { wfsp with
      ready := ringWf_of_holds hheld
      openings := slabWf_of_holds hheldO
      openingSlots := by rw [oslots]; exact wf.openingSlots
      openingKeys := keys_of_own hheldO (·.id) oOwn
      caps := wfsp.caps.keep rfl rfl rfl rfl hlen rfl rfl rfl
      disjoint := fun ch mem o mo => by
        simp only [olist, List.mem_append, List.mem_singleton] at mo
        rcases mo with old | rfl
        · exact wfsp.disjoint ch mem o old
        · exact chIds ch mem }
  refine taken (s' := { s with channels := chs, ready := r', openings := o' }) (obs := .None) r
    ?_ wf' rfl rfl ?_
  · simp [step.Ssh.step, step.Ssh.on_open_local, hc, room_eq, room, act, hact, hcr, hcrb, hal, oa,
      hoa, ao, hao, x, sd, hsd, hsp, chanType_clone laws, lift, hins, o0, hpush]
  obtain ⟨sendValid, sendFits⟩ := Bool.and_eq_true_iff.mp hsd
  rw [hx] at sendValid sendFits
  have st := SshSpec.Transition.step _ (.openLocal (chanType m kind)) _ valid
    (SshSpec.EngineStep.openLocal (view m c s) (chanType m kind) (u32 id)
      (by simpa [view] using hc) (by simpa [SshSpec.readyRoom, view] using room) hact chroom hid
      hoa (by rw [user]; exact hao) sendValid sendFits)
  have after : view m c { s with channels := chs, ready := r', openings := o' } =
      SshSpec.openLocal c (view m c s) (u32 id) (chanType m kind) := by
    have e1 : view m c { s with channels := chs, ready := r', openings := o' } =
        { view m c { s with channels := chs } with
          openings := (slabList o').map (opening m)
          ready := (ringList r').map (msg m) } := rfl
    obtain ⟨so, sr, -⟩ := spent_rest (view m c s) (chanType m kind) false
    rw [e1, vsp, olist, ringList_of_holds hheld, List.map_append, List.map_append]
    have e2 : (slabList s.openings).map (opening m) = (spent (view m c s) (chanType m kind) false).openings := by
      rw [so]; rfl
    have e3 : (ringList s.ready).map (msg m) = (spent (view m c s) (chanType m kind) false).ready := by
      rw [sr]; rfl
    rw [e2, e3]
    simp only [List.map_cons, List.map_nil, hx, opening, o0, ← ag.receiveWindow,
      ← ag.receiveMaxPacket]
    rfl
  rw [after]
  simpa [observation, SshSpec.observe] using st

end SshRefines

#print axioms SshRefines.openLocal_refines
#print axioms SshRefines.allocate_spec
#print axioms SshRefines.spend_x11_spec
#print axioms SshRefines.outgoing_open_allowed_spec
