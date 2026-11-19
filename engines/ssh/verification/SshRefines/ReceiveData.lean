import SshRefines.Incoming
import SshRefines.Read

/-! # Received channel data (RFC 4254 sections 5.2, 6.6)

`receive_data_spec`: `receive_data` on the channel in slot `pos` is
`SshSpec.receiveData` of the view. Data after EOF or CLOSE, or longer than
our maximum packet, is a protocol error; otherwise the part inside the
window is kept, in order, with its type, and the window shrinks by its
length. The cut goes through the world's `part` inside its documented range
(`Laws.part`: from 0 to the window, below the data's length). Room in the
channel's segment ring is asked only where the Rust pushes: no EOF or CLOSE
received, the data within our maximum packet, and some data kept. That is
where `process` waits while the ring is full (`SshSpec.bufferFull`); the
three refusals need no room. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_ssh

namespace SshRefines

open RingProofs View SlabProofs

variable {B N M A W : Type}

theorem receive_data_spec (bi : world.Bytes B) (wi : world.World W B N M)
    (ai : world.Accounts A B) (m : Model B N M A) (c : SshSpec.Config)
    (s : engine.Ssh B W A N M) (wf : Wf s) (laws : Laws bi wi ai m c s.world)
    (out : (ringList s.output).length + 1 < s.output.slots.val.length)
    (notices : (ringList s.notices).length < s.notices.slots.val.length)
    {pos : Usize} {ch : engine.Channel B} (held : s.channels.slots.val[pos.val]? = some (some ch))
    (code : Option Std.U32) (data : B)
    (room : ch.received_eof = false → ch.received_close = false →
      (m.bytes data).length ≤ ch.own_max.val →
      (m.bytes data).take ch.receive_window.val ≠ [] →
      (ringList ch.buffered).length < ch.buffered.slots.val.length) :
    ∃ s', connection.Ssh.receive_data bi wi ai s pos code data = ok s' ∧ Wf s' ∧ Keeps s s' ∧
      view m c s' = SshSpec.receiveData (view m c s) (channel m ch) (code.map u32)
        (m.bytes data) := by
  have hs : slotItem s.channels pos.val = some ch := by unfold slotItem; rw [held]
  obtain ⟨back, hget, hback⟩ := get_mut_spec s.channels pos
  rw [hs] at hget
  have backAt := fun y => hback ch hs y
  have same : back (some ch) = s.channels := by
    obtain ⟨bslots, border, blen⟩ := backAt ch
    exact written_same held ⟨bslots, border, blen⟩
  have eta : ({ s with channels := s.channels } : engine.Ssh B W A N M) = s := rfl
  have rings := wf.channelRings ch (by
    obtain ⟨ks, h⟩ := wf.channels
    obtain ⟨k, hk, hk', e, x⟩ := slotItem_some h hs
    rw [slabList_of_holds h]
    exact x ▸ List.getElem_mem hk)
  have bufWf : Holds ch.buffered (ringList ch.buffered) := rings.1
  obtain ⟨sl, hsl, hslv⟩ := laws.asRef data
  have hlen : sl.val.length = (m.bytes data).length := by rw [← hslv, List.length_map]
  obtain ⟨dis, hdis, wdis, kdis, vdis⟩ := disconnect_spec bi wi ai m c s wf laws out notices
    engine.PROTOCOL_ERROR
  rw [protocol_error] at vdis
  unfold connection.Ssh.receive_data SshSpec.receiveData
  -- The three refusals.
  by_cases e1 : ch.received_eof = true
  · refine ⟨dis, by simp [hget, hsl, e1, same, hdis], wdis, kdis, ?_⟩
    rw [vdis]; simp [channel, e1]
  by_cases e2 : ch.received_close = true
  · refine ⟨dis, by simp [hget, hsl, e1, e2, same, hdis], wdis, kdis, ?_⟩
    rw [vdis]; simp [channel, e2]
  have ownCast : (UScalar.cast .Usize ch.own_max).val = ch.own_max.val := by simp
  by_cases e3 : (m.bytes data).length > ch.own_max.val
  · have big : Slice.len sl > UScalar.cast .Usize ch.own_max := by
      have : (Slice.len sl).val = sl.val.length := by simp
      scalar_tac
    have nle : ¬ sl.val.length ≤ ch.own_max.val := by omega
    refine ⟨dis, by simp [hget, hsl, e1, e2, lift, nle, same, hdis], wdis, kdis, ?_⟩
    rw [vdis]; simp [channel, u32_toNat', e3]
  have small : ¬ Slice.len sl > UScalar.cast .Usize ch.own_max := by
    have : (Slice.len sl).val = sl.val.length := by simp
    scalar_tac
  have smallN : ¬ ch.own_max.val < sl.val.length := by omega
  have e3' : ¬ (u32 ch.own_max).toNat < (m.bytes data).length := by rw [u32_toNat']; omega
  have ok3 : ¬ (m.bytes data).length > (channel m ch).ownMax.toNat := by
    simpa [channel, u32_toNat'] using e3
  have n1 := e1
  have n2 := e2
  simp only [Bool.not_eq_true] at e1 e2
  -- What fits the window.
  have l1 : (Slice.len sl).val = sl.val.length := by simp
  have lenv : (Slice.len sl).val = (m.bytes data).length := by rw [l1, hlen]
  have winCast : (UScalar.cast .Usize ch.receive_window).val = ch.receive_window.val := by simp
  let tk : Usize := if (Slice.len sl) ≤ (UScalar.cast .Usize ch.receive_window) then (Slice.len sl) else (UScalar.cast .Usize ch.receive_window)
  have tkv : tk.val = min (m.bytes data).length ch.receive_window.val := by
    simp only [tk]; split <;> scalar_tac
  have htk : (if (Slice.len sl) ≤ (UScalar.cast .Usize ch.receive_window) then ok (Slice.len sl) else ok (UScalar.cast .Usize ch.receive_window) : Result Usize) = ok tk := by
    simp only [tk]; split <;> rfl
  have tkCast : (UScalar.cast .U32 tk).val = tk.val := by
    have : tk.val ≤ ch.receive_window.val := by rw [tkv]; omega
    have := ch.receive_window.hBounds
    simp only [UScalar.cast_val_eq, UScalarTy.numBits]; scalar_tac
  obtain ⟨i2, hi2, hi2v⟩ := ok_of_spec (U32.sub_spec (x := ch.receive_window)
    (y := UScalar.cast .U32 tk) (by rw [tkCast, tkv]; omega))
  have takeLen : ((m.bytes data).take (channel m ch).receiveWindow).length = tk.val := by
    simp [channel, tkv, Nat.min_comm]
  have winAfter : i2.val = (channel m ch).receiveWindow -
      ((m.bytes data).take (channel m ch).receiveWindow).length := by
    rw [hi2v.1, tkCast, takeLen]; rfl
  have htk2 : (if sl.val.length ≤ ch.receive_window.val then ok (Slice.len sl)
      else ok (UScalar.cast .Usize ch.receive_window) : Result Usize) = ok tk := by
    simp only [tk]
    by_cases h : sl.val.length ≤ ch.receive_window.val
    · have h' : Slice.len sl ≤ UScalar.cast .Usize ch.receive_window := by scalar_tac
      simp only [h, h', ↓reduceIte]
    · have h' : ¬ Slice.len sl ≤ UScalar.cast .Usize ch.receive_window := by scalar_tac
      simp only [h, h', ↓reduceIte]
  by_cases hk0 : tk > 0#usize
  · have kept : (m.bytes data).take (channel m ch).receiveWindow ≠ [] := by
      intro e
      have := congrArg List.length e
      rw [takeLen] at this
      simp at this; scalar_tac
    have free := room e1 e2 (by omega) (by simpa [channel] using kept)
    -- The kept bytes: a part when the window cuts the data, else all of it.
    obtain ⟨bytes, hbytes, hbv⟩ : ∃ bytes,
        (if tk < (Slice.len sl) then bi.part data 0#usize tk else ok data) = ok bytes ∧
          m.bytes bytes = (m.bytes data).take (channel m ch).receiveWindow := by
      by_cases cut : tk < (Slice.len sl)
      · obtain ⟨p, hp, hpv⟩ := laws.part data 0#usize tk (by simp) (by rw [← lenv]; scalar_tac)
        refine ⟨p, by simp [cut, hp], ?_⟩
        rw [hpv]
        have z : (0#usize : Usize).val = 0 := rfl
        rw [z, List.drop_zero, Nat.sub_zero, tkv]
        simp only [channel]
        rcases Nat.le_total ch.receive_window.val (m.bytes data).length with h | h
        · rw [Nat.min_eq_right h]
        · rw [Nat.min_eq_left h, List.take_of_length_le (le_refl _), List.take_of_length_le h]
      · refine ⟨data, by simp [cut], ?_⟩
        rw [List.take_of_length_le]
        simp only [channel]
        have : (Slice.len sl).val ≤ tk.val := by scalar_tac
        rw [tkv] at this
        omega
    obtain ⟨r', hp, hh, hl⟩ := push_spec ch.buffered _ bufWf
      ({ code, bytes } : engine.Segment B) free
    let ch' : engine.Channel B := { ch with receive_window := i2, buffered := r' }
    obtain ⟨bslots, border, blen⟩ := backAt ch'
    have w : Written s.channels (back (some ch')) pos.val ch' := ⟨bslots, border, blen⟩
    have wfw := Wf.rewritten (ch' := ch') wf held rfl (ringWf_of_holds hh) hl rfl rfl w
    have put := put_channel_view (m := m) (c := c) (ch' := ch') wf held rfl rfl rfl w
    refine ⟨{ s with channels := back (some ch') }, by
        simp [hget, hsl, n1, n2, lift, smallN]
        rw [htk2, bind_ok, hi2, bind_ok]
        have hk1 : 0 < tk.val := by scalar_tac
        have hb2 : (if tk.val < sl.val.length then bi.part data 0#usize tk else ok data) = ok bytes := by
          by_cases h : tk < Slice.len sl
          · have h2 : tk.val < sl.val.length := by scalar_tac
            simp only [h, h2, ↓reduceIte] at hbytes ⊢; exact hbytes
          · have h2 : ¬ tk.val < sl.val.length := by scalar_tac
            simp only [h, h2, ↓reduceIte] at hbytes ⊢; exact hbytes
        simp [hk1, hb2, hp, ch']
        simp only [e1, e2], wfw,
      ⟨rfl, rfl⟩, ?_⟩
    rw [put]
    simp only [channel] at winAfter kept
    simp [channel, ch', ringList_of_holds hh, segment, hbv, winAfter, kept, e1, e2, e3']
  · have hn0 : (m.bytes data).take (channel m ch).receiveWindow = [] := by
      apply List.eq_nil_of_length_eq_zero
      rw [takeLen]; scalar_tac
    let ch' : engine.Channel B := { ch with receive_window := i2 }
    obtain ⟨bslots, border, blen⟩ := backAt ch'
    have w : Written s.channels (back (some ch')) pos.val ch' := ⟨bslots, border, blen⟩
    have wfw := Wf.written (ch' := ch') wf held rfl rfl rfl rfl w
    have put := put_channel_view (m := m) (c := c) (ch' := ch') wf held rfl rfl rfl w
    refine ⟨{ s with channels := back (some ch') }, by
        simp [hget, hsl, n1, n2, lift, smallN]
        rw [htk2, bind_ok, hi2, bind_ok]
        have hk1 : ¬ 0 < tk.val := by scalar_tac
        simp [hk1, ch']
        simp only [e1, e2], wfw, ⟨rfl, rfl⟩, ?_⟩
    rw [put]
    simp only [channel] at winAfter hn0
    simp [e1, e2, e3', hn0, channel, ch', winAfter]

end SshRefines

#print axioms SshRefines.receive_data_spec
