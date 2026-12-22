module

public import ByteStreamProofs.Effect.Socket.ResultBind
import all FictionetInterfaceByteStream.Groups.socket_State_recv_one

@[expose] public section

open Aeneas Aeneas.Std Result
open fictionet_core
open fictionet_interface_byte_stream fictionet_interface_byte_stream.socket
  fictionet_interface_byte_stream.buffers byte_stream.octets

set_option autoImplicit false

namespace SocketEffect

variable {B S M : Type} {N : Usize}

/-- Requested allocation length for `State.recv_one`. -/
def recvWant (s : State B N) (ready : Usize) : Usize :=
  if ready > s.segment then s.segment else ready

/-- Mutable destination slice prepared from an allocated receive buffer. -/
structure RecvPrep (inst : core.convert.AsRef B (Slice U8))
    (asMut : core.convert.AsMut B (Slice U8)) (mk : MakeBuffer M B)
    (s : State B N) (make : M) (ready : Usize)
    (make1 : M) (cap : Usize) (dst : Slice U8) where
  buf : B
  sRef : Slice U8
  sMut : Slice U8
  asMutBack : Slice U8 → B
  buf1 : B
  sMut1 : Slice U8
  asMutBack1 : Slice U8 → B
  getMutBack : Option (Slice U8) → Slice U8
  alloc_eq : mk.alloc make (recvWant s ready) = ok (some buf, make1)
  as_ref_eq : inst.as_ref buf = ok sRef
  as_mut_eq : asMut.as_mut buf = ok (sMut, asMutBack)
  valid_buf : ((Slice.len sMut = 0#usize) || (Slice.len sRef > s.backing)) = false
  cap_eq : (buf1, cap) =
    if Slice.len sMut > s.segment then (asMutBack sMut, s.segment)
    else (asMutBack sMut, Slice.len sMut)
  as_mut1_eq : asMut.as_mut buf1 = ok (sMut1, asMutBack1)
  get_mut_eq : core.slice.Slice.get_mut
    (core.slice.index.SliceIndexRangeToUsizeSlice U8) sMut1 { «end» := cap } =
    ok (some dst, getMutBack)

/-- Reconstructs the owned buffer `B` after `facade.recv_data` writes `dst1`. -/
def RecvPrep.rebuild {inst : core.convert.AsRef B (Slice U8)}
    {asMut : core.convert.AsMut B (Slice U8)} {mk : MakeBuffer M B}
    {s : State B N} {make make1 : M} {ready cap : Usize} {dst : Slice U8}
    (p : RecvPrep inst asMut mk s make ready make1 cap dst) (dst1 : Slice U8) : B :=
  p.asMutBack1 (p.getMutBack (some dst1))

/-- Complete branching effect relation for `State.recv_one`. -/
inductive RecvOneRun (inst : core.convert.AsRef B (Slice U8))
    (asMut : core.convert.AsMut B (Slice U8)) (cl : core.clone.Clone B)
    (facade : TcpSocketFacade S) (mk : MakeBuffer M B)
    (s : State B N) (tcp : S) (make : M) (ready : Usize) :
    StepOutcome → State B N → S → M → Prop
  | allocNone {make1} :
      mk.alloc make (recvWant s ready) = ok (none, make1) →
      RecvOneRun inst asMut cl facade mk s tcp make ready .StopIdle s tcp make1
  | badBuffer {buf make1 sRef sMut back} :
      mk.alloc make (recvWant s ready) = ok (some buf, make1) →
      inst.as_ref buf = ok sRef →
      asMut.as_mut buf = ok (sMut, back) →
      ((Slice.len sMut = 0#usize) || (Slice.len sRef > s.backing)) = true →
      RecvOneRun inst asMut cl facade mk s tcp make ready .StopIdle s tcp make1
  | getMutNone {buf make1 sRef sMut back buf1 cap sMut1 back1 gback} :
      mk.alloc make (recvWant s ready) = ok (some buf, make1) →
      inst.as_ref buf = ok sRef →
      asMut.as_mut buf = ok (sMut, back) →
      ((Slice.len sMut = 0#usize) || (Slice.len sRef > s.backing)) = false →
      (buf1, cap) = (if Slice.len sMut > s.segment then (back sMut, s.segment)
        else (back sMut, Slice.len sMut)) →
      asMut.as_mut buf1 = ok (sMut1, back1) →
      core.slice.Slice.get_mut
        (core.slice.index.SliceIndexRangeToUsizeSlice U8) sMut1 { «end» := cap } =
        ok (none, gback) →
      RecvOneRun inst asMut cl facade mk s tcp make ready .StopIdle s tcp make1
  | dataZero {make1 cap dst tcp1 dst1}
      (p : RecvPrep inst asMut mk s make ready make1 cap dst) :
      facade.recv_data tcp dst = ok (.Data 0#usize, tcp1, dst1) →
      RecvOneRun inst asMut cl facade mk s tcp make ready .StopIdle s tcp1 make1
  | pushed {make1 cap dst n tcp1 dst1 o2 span b}
      (p : RecvPrep inst asMut mk s make ready make1 cap dst) :
      facade.recv_data tcp dst = ok (.Data n, tcp1, dst1) →
      n ≠ 0#usize →
      Octets.new inst (p.rebuild dst1) = ok o2 →
      Octets.part inst cl o2 0#usize (if n > cap then cap else n) = ok span →
      Buffers.push inst s.recv.buffers span = ok (.Ok (), b) →
      RecvOneRun inst asMut cl facade mk s tcp make ready .More
        { s with recv := { s.recv with buffers := b } } tcp1 make1
  | pushRefused {make1 cap dst n tcp1 dst1 o2 span span1 b}
      (p : RecvPrep inst asMut mk s make ready make1 cap dst) :
      facade.recv_data tcp dst = ok (.Data n, tcp1, dst1) →
      n ≠ 0#usize →
      Octets.new inst (p.rebuild dst1) = ok o2 →
      Octets.part inst cl o2 0#usize (if n > cap then cap else n) = ok span →
      Buffers.push inst s.recv.buffers span = ok (.Err span1, b) →
      RecvOneRun inst asMut cl facade mk s tcp make ready .StopIdle
        { s with recv := { s.recv with buffers := b } } tcp1 make1
  | empty {make1 cap dst tcp1 dst1}
      (p : RecvPrep inst asMut mk s make ready make1 cap dst) :
      facade.recv_data tcp dst = ok (.Empty, tcp1, dst1) →
      RecvOneRun inst asMut cl facade mk s tcp make ready .StopIdle s tcp1 make1
  | finished {make1 cap dst tcp1 dst1}
      (p : RecvPrep inst asMut mk s make ready make1 cap dst) :
      facade.recv_data tcp dst = ok (.Finished, tcp1, dst1) →
      RecvOneRun inst asMut cl facade mk s tcp make ready .StopChanged
        { s with recv := { s.recv with sealed := true } } tcp1 make1
  | reset {make1 cap dst tcp1 dst1 s1 cause}
      (p : RecvPrep inst asMut mk s make ready make1 cap dst) :
      facade.recv_data tcp dst = ok (.Reset, tcp1, dst1) →
      cause.code = 1#u64 →
      State.fail inst s cause = ok s1 →
      RecvOneRun inst asMut cl facade mk s tcp make ready .StopChanged s1 tcp1 make1

private theorem want_eq_ok (s : State B N) (ready : Usize) :
    (if ready > s.segment then ok s.segment else ok ready) = ok (recvWant s ready) := by
  unfold recvWant
  split <;> rfl

private theorem cap_pair_eq_ok {s : State B N} {sMut : Slice U8} {back : Slice U8 → B} :
    (if Slice.len sMut > s.segment then ok (back sMut, s.segment)
      else ok (back sMut, Slice.len sMut)) =
    ok (if Slice.len sMut > s.segment then (back sMut, s.segment)
      else (back sMut, Slice.len sMut)) := by
  split <;> rfl

private theorem taken_pair_eq_ok {buf : B} {n cap : Usize} :
    (if n > cap then ok (buf, cap) else ok (buf, n)) =
    ok (buf, if n > cap then cap else n) := by
  split <;> rfl

theorem state_recv_one_effect (inst : core.convert.AsRef B (Slice U8))
    (asMut : core.convert.AsMut B (Slice U8)) (cl : core.clone.Clone B)
    (facade : TcpSocketFacade S) (mk : MakeBuffer M B)
    (s : State B N) (tcp : S) (make : M) (ready : Usize)
    (out : StepOutcome) (s' : State B N) (tcp' : S) (make' : M) :
    State.recv_one inst asMut cl facade mk s tcp make ready = ok (out, s', tcp', make') ↔
      RecvOneRun inst asMut cl facade mk s tcp make ready out s' tcp' make' := by
  constructor
  · intro h
    unfold State.recv_one at h
    rw [want_eq_ok, bind_ok] at h
    obtain ⟨⟨o, make1⟩, halloc, h⟩ := bind_prod_eq_ok_elim h
    cases o with
    | none =>
      simp only [ok.injEq, Prod.mk.injEq] at h
      obtain ⟨ho, hs, ht, hm⟩ := h; subst ho; subst hs; subst ht; subst hm
      exact .allocNone halloc
    | some buf =>
      obtain ⟨sRef, href, h⟩ := bind_eq_ok_elim h
      obtain ⟨⟨sMut, back⟩, hmut, h⟩ := bind_prod_eq_ok_elim h
      by_cases hbad : ((Slice.len sMut = 0#usize) || (Slice.len sRef > s.backing)) = true
      · rw [ite_t hbad] at h
        simp only [ok.injEq, Prod.mk.injEq] at h
        obtain ⟨ho, hs, ht, hm⟩ := h; subst ho; subst hs; subst ht; subst hm
        exact .badBuffer halloc href hmut hbad
      · have hgood : ((Slice.len sMut = 0#usize) || (Slice.len sRef > s.backing)) = false :=
          Bool.eq_false_iff.mpr hbad
        rw [ite_f hbad] at h
        obtain ⟨⟨buf1, cap⟩, hcap, h⟩ := bind_prod_eq_ok_elim h
        have hcapEq : (buf1, cap) =
            if Slice.len sMut > s.segment then (back sMut, s.segment)
            else (back sMut, Slice.len sMut) := by
          rw [cap_pair_eq_ok] at hcap
          exact (ok.injEq.mp hcap).symm
        obtain ⟨⟨sMut1, back1⟩, hmut1, h⟩ := bind_prod_eq_ok_elim h
        obtain ⟨⟨o1, gback⟩, hget, h⟩ := bind_prod_eq_ok_elim h
        cases o1 with
        | none =>
          simp only [ok.injEq, Prod.mk.injEq] at h
          obtain ⟨ho, hs, ht, hm⟩ := h; subst ho; subst hs; subst ht; subst hm
          exact .getMutNone halloc href hmut hgood hcapEq hmut1 hget
        | some dst =>
          let prep : RecvPrep inst asMut mk s make ready make1 cap dst := {
            buf := buf
            sRef := sRef
            sMut := sMut
            asMutBack := back
            buf1 := buf1
            sMut1 := sMut1
            asMutBack1 := back1
            getMutBack := gback
            alloc_eq := halloc
            as_ref_eq := href
            as_mut_eq := hmut
            valid_buf := hgood
            cap_eq := hcapEq
            as_mut1_eq := hmut1
            get_mut_eq := hget
          }
          obtain ⟨⟨outcome, tcp1, dst1⟩, hrecv, h⟩ := bind_prod3_eq_ok_elim h
          dsimp only at h
          cases outcome with
          | Data n =>
            dsimp only at h
            by_cases hz : n = 0#usize
            · subst hz
              rw [ite_t rfl] at h
              simp only [ok.injEq, Prod.mk.injEq] at h
              obtain ⟨ho, hs, ht, hm⟩ := h; subst ho; subst hs; subst ht; subst hm
              exact .dataZero prep hrecv
            · rw [ite_f hz] at h
              have htEq : (if n > cap then ok (back1 (gback (some dst1)), cap)
                  else ok (back1 (gback (some dst1)), n)) =
                ok (prep.rebuild dst1, if n > cap then cap else n) := taken_pair_eq_ok
              rw [htEq, bind_ok_prod] at h
              obtain ⟨o2, ho2, h⟩ := bind_eq_ok_elim h
              obtain ⟨span, hpart, h⟩ := bind_eq_ok_elim h
              obtain ⟨⟨pr, b⟩, hpush, h⟩ := bind_prod_eq_ok_elim h
              dsimp only at h
              cases pr with
              | Ok u =>
                cases u
                simp only [ok.injEq, Prod.mk.injEq] at h
                obtain ⟨ho, hs, ht, hm⟩ := h; subst ho; subst hs; subst ht; subst hm
                exact .pushed prep hrecv hz ho2 hpart hpush
              | Err span1 =>
                simp only [ok.injEq, Prod.mk.injEq] at h
                obtain ⟨ho, hs, ht, hm⟩ := h; subst ho; subst hs; subst ht; subst hm
                exact .pushRefused prep hrecv hz ho2 hpart hpush
          | Empty =>
            simp only [ok.injEq, Prod.mk.injEq] at h
            obtain ⟨ho, hs, ht, hm⟩ := h; subst ho; subst hs; subst ht; subst hm
            exact .empty prep hrecv
          | Finished =>
            simp only [ok.injEq, Prod.mk.injEq] at h
            obtain ⟨ho, hs, ht, hm⟩ := h; subst ho; subst hs; subst ht; subst hm
            exact .finished prep hrecv
          | Reset =>
            obtain ⟨s1, hf, h⟩ := bind_eq_ok_elim h
            simp only [ok.injEq, Prod.mk.injEq] at h
            obtain ⟨ho, hs, ht, hm⟩ := h; subst ho; subst hs; subst ht; subst hm
            exact .reset prep hrecv rfl hf
  · intro h
    cases h with
    | allocNone halloc =>
      unfold State.recv_one; rw [want_eq_ok, bind_ok, halloc, bind_ok_prod]
    | badBuffer halloc href hmut hbad =>
      unfold State.recv_one; rw [want_eq_ok, bind_ok, halloc, bind_ok_prod]; dsimp only
      rw [href, bind_ok, hmut, bind_ok_prod, ite_t hbad]
    | getMutNone halloc href hmut hgood hcapEq hmut1 hget =>
      unfold State.recv_one; rw [want_eq_ok, bind_ok, halloc, bind_ok_prod]; dsimp only
      rw [href, bind_ok, hmut, bind_ok_prod]
      rw [ite_f (by rw [hgood]; exact Bool.false_ne_true), cap_pair_eq_ok, ← hcapEq, bind_ok_prod]
      rw [hmut1, bind_ok_prod, hget, bind_ok_prod]
    | dataZero p hrecv =>
      unfold State.recv_one; rw [want_eq_ok, bind_ok, p.alloc_eq, bind_ok_prod]; dsimp only
      rw [p.as_ref_eq, bind_ok, p.as_mut_eq, bind_ok_prod]
      rw [ite_f (by rw [p.valid_buf]; exact Bool.false_ne_true), cap_pair_eq_ok, ← p.cap_eq,
        bind_ok_prod]
      rw [p.as_mut1_eq, bind_ok_prod, p.get_mut_eq, bind_ok_prod]; dsimp only
      rw [hrecv, bind_ok_prod3]; dsimp only; rw [ite_t rfl]
    | @pushed _ cap _ n _ dst1 _ _ _ p hrecv hz ho2 hpart hpush =>
      unfold State.recv_one; rw [want_eq_ok, bind_ok, p.alloc_eq, bind_ok_prod]; dsimp only
      rw [p.as_ref_eq, bind_ok, p.as_mut_eq, bind_ok_prod]
      rw [ite_f (by rw [p.valid_buf]; exact Bool.false_ne_true), cap_pair_eq_ok, ← p.cap_eq,
        bind_ok_prod]
      rw [p.as_mut1_eq, bind_ok_prod, p.get_mut_eq, bind_ok_prod]; dsimp only
      rw [hrecv, bind_ok_prod3]; dsimp only; rw [ite_f hz]
      have htEq : (if n > cap then ok (p.asMutBack1 (p.getMutBack (some dst1)), cap)
          else ok (p.asMutBack1 (p.getMutBack (some dst1)), n)) =
        ok (p.rebuild dst1, if n > cap then cap else n) := taken_pair_eq_ok
      rw [htEq, bind_ok_prod, ho2, bind_ok, hpart, bind_ok, hpush, bind_ok_prod]
    | @pushRefused _ cap _ n _ dst1 _ _ _ _ p hrecv hz ho2 hpart hpush =>
      unfold State.recv_one; rw [want_eq_ok, bind_ok, p.alloc_eq, bind_ok_prod]; dsimp only
      rw [p.as_ref_eq, bind_ok, p.as_mut_eq, bind_ok_prod]
      rw [ite_f (by rw [p.valid_buf]; exact Bool.false_ne_true), cap_pair_eq_ok, ← p.cap_eq,
        bind_ok_prod]
      rw [p.as_mut1_eq, bind_ok_prod, p.get_mut_eq, bind_ok_prod]; dsimp only
      rw [hrecv, bind_ok_prod3]; dsimp only; rw [ite_f hz]
      have htEq : (if n > cap then ok (p.asMutBack1 (p.getMutBack (some dst1)), cap)
          else ok (p.asMutBack1 (p.getMutBack (some dst1)), n)) =
        ok (p.rebuild dst1, if n > cap then cap else n) := taken_pair_eq_ok
      rw [htEq, bind_ok_prod, ho2, bind_ok, hpart, bind_ok, hpush, bind_ok_prod]
    | empty p hrecv =>
      unfold State.recv_one; rw [want_eq_ok, bind_ok, p.alloc_eq, bind_ok_prod]; dsimp only
      rw [p.as_ref_eq, bind_ok, p.as_mut_eq, bind_ok_prod]
      rw [ite_f (by rw [p.valid_buf]; exact Bool.false_ne_true), cap_pair_eq_ok, ← p.cap_eq,
        bind_ok_prod]
      rw [p.as_mut1_eq, bind_ok_prod, p.get_mut_eq, bind_ok_prod]; dsimp only
      rw [hrecv, bind_ok_prod3]
    | finished p hrecv =>
      unfold State.recv_one; rw [want_eq_ok, bind_ok, p.alloc_eq, bind_ok_prod]; dsimp only
      rw [p.as_ref_eq, bind_ok, p.as_mut_eq, bind_ok_prod]
      rw [ite_f (by rw [p.valid_buf]; exact Bool.false_ne_true), cap_pair_eq_ok, ← p.cap_eq,
        bind_ok_prod]
      rw [p.as_mut1_eq, bind_ok_prod, p.get_mut_eq, bind_ok_prod]; dsimp only
      rw [hrecv, bind_ok_prod3]
    | reset p hrecv hcode hf =>
      rename_i cause
      cases cause
      dsimp only at hcode
      subst hcode
      unfold State.recv_one; rw [want_eq_ok, bind_ok, p.alloc_eq, bind_ok_prod]; dsimp only
      rw [p.as_ref_eq, bind_ok, p.as_mut_eq, bind_ok_prod]
      rw [ite_f (by rw [p.valid_buf]; exact Bool.false_ne_true), cap_pair_eq_ok, ← p.cap_eq,
        bind_ok_prod]
      rw [p.as_mut1_eq, bind_ok_prod, p.get_mut_eq, bind_ok_prod]; dsimp only
      rw [hrecv, bind_ok_prod3]; dsimp only; rw [hf, bind_ok]

end SocketEffect
