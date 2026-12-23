import FictionetLayerTcp.Groups.Tcp_Insts_Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal_prepare
import Library

/-! # `Tcp::prepare`, the one place TCP's proofs read it

`prepare` asks `choose_len` what to send next and gives IP the header for it
(`PrepareRun`): nothing, the first owed reset, or a segment of the row that was
chosen. The tables are left as `choose_len` leaves them.

`Tcp.layer_prepare_eq` states the call as the translation writes it, for the
stack proofs that still read it so. It is the only proof of the TCP layer that unfolds
`fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare`;
proofs of the stack still do.
-/

open Aeneas Aeneas.Std Result ControlFlow Error
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

/-- `Tcp::prepare` as the translation writes it. -/
theorem Tcp.layer_prepare_eq
    {M : Type _} {Clause0_Buffer : Type _} {Clause0_Runs : Type _} {Clause0_Rows : Type _} {Clause0_Owed : Type _} (memoryMemoryInst : memory.Memory M Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed) (self : Tcp M Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed) (now : Std.U64) :
    fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare memoryMemoryInst self now =
      ((do
      let (o, self1) ← Tcp.choose_len memoryMemoryInst self now
      match o with
      | none => ok (none, self1)
      | some len =>
        match self1.prepared with
        | Prepared.Nothing => ok (none, self1)
        | Prepared.Reset =>
          let s ←
            memoryMemoryInst.coreconvertAsRefSelf_OwedSliceOwedInst.as_ref
              self1.owed
          let o1 ← Slice.index_usize s self1.owed_start
          let requested ← send_of_owed o1 len
          ok (some { len, requested, least := 0#usize }, self1)
        | Prepared.Row «at» =>
          let o1 ←
            memoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row
              self1.rows «at»
          match o1 with
          | none => ok (none, self1)
          | some row =>
            let i ← lift (row.incarnation.cold_mask &&& conn.COLD_TX)
            let (b, (tos, hop_limit)) ←
              if i != 0#u8
              then
                do
                let p ←
                  tx_ip_fields
                    memoryMemoryInst.coreconvertAsRefSelf_BufferSliceU8Inst
                    memoryMemoryInst.coreconvertAsMutSelf_BufferSliceU8Inst
                    memoryMemoryInst.coreconvertAsRefSelf_RunsSliceRunInst
                    memoryMemoryInst.coreconvertAsMutSelf_RunsSliceRunInst row
                    self1.built.plan
                ok (self1.built, p)
              else ok (self1.built, (0#u8, none))
            let requested ←
              send_of_with row.incarnation.ends.network len tos hop_limit
            ok (some { len, requested, least := 0#usize },
              { self1 with built := b })
      ) : Result ((Option (fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend Std.U32 Unit))) × (Tcp M Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed))) := rfl

variable {M Bf Rn Rw Ow : Type _} (mem : memory.Memory M Bf Rn Rw Ow)

/-- What `prepare` answers and the tables it leaves. -/
inductive PrepareRun (before : Tcp M Bf Rn Rw Ow) (now : U64) :
    Option (fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)) →
      Tcp M Bf Rn Rw Ow → Prop
  | quiet {after : Tcp M Bf Rn Rw Ow}
      (chosen : Tcp.choose_len mem before now = ok (none, after)) :
      PrepareRun before now none after
  | nothing {len : Usize} {after : Tcp M Bf Rn Rw Ow}
      (chosen : Tcp.choose_len mem before now = ok (some len, after))
      (prepared : after.prepared = .Nothing) :
      PrepareRun before now none after
  | reset {len : Usize} {after : Tcp M Bf Rn Rw Ow} {owed : Slice Owed} {reply : Owed}
      {requested : fictionet_interface_datagrams.IpSend U32 Unit}
      (chosen : Tcp.choose_len mem before now = ok (some len, after))
      (prepared : after.prepared = .Reset)
      (view : mem.coreconvertAsRefSelf_OwedSliceOwedInst.as_ref after.owed = ok owed)
      (first : Slice.index_usize owed after.owed_start = ok reply)
      (request : send_of_owed reply len = ok requested) :
      PrepareRun before now (some { len, requested, least := 0#usize }) after
  | gone {len at_ : Usize} {after : Tcp M Bf Rn Rw Ow}
      (chosen : Tcp.choose_len mem before now = ok (some len, after))
      (prepared : after.prepared = .Row at_)
      (read : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row after.rows at_ = ok none) :
      PrepareRun before now none after
  | row {len at_ : Usize} {after : Tcp M Bf Rn Rw Ow} {row : conn.Conn Bf Rn}
      {tos : U8} {hop_limit : Option U8}
      {requested : fictionet_interface_datagrams.IpSend U32 Unit}
      (chosen : Tcp.choose_len mem before now = ok (some len, after))
      (prepared : after.prepared = .Row at_)
      (read : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row after.rows at_ =
        ok (some row))
      (fields : (if row.incarnation.cold_mask &&& conn.COLD_TX != 0#u8 then
          tx_ip_fields mem.coreconvertAsRefSelf_BufferSliceU8Inst
            mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
            mem.coreconvertAsMutSelf_RunsSliceRunInst row after.built.plan
        else ok (0#u8, none)) = ok (tos, hop_limit))
      (request : send_of_with row.incarnation.ends.network len tos hop_limit = ok requested) :
      PrepareRun before now (some { len, requested, least := 0#usize }) after

/-- `prepare` ends exactly as `PrepareRun` says. -/
theorem Tcp.prepare_effect (before : Tcp M Bf Rn Rw Ow) (now : U64)
    (header : Option (fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)))
    (after : Tcp M Bf Rn Rw Ow) :
    Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare mem before now =
        ok (header, after) ↔
      PrepareRun mem before now header after := by
  rw [Tcp.layer_prepare_eq]
  constructor
  · intro run
    obtain ⟨⟨offered, between⟩, chosen, run⟩ := Library.bind_ok_inv run
    simp only [uncurry_apply_pair] at run
    cases offered with
    | none => obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run; exact .quiet chosen
    | some len =>
      cases prepared : between.prepared with
      | Nothing =>
        simp only [prepared] at run
        obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
        exact .nothing chosen prepared
      | Reset =>
        simp only [prepared] at run
        obtain ⟨_, view, run⟩ := Library.bind_ok_inv run
        obtain ⟨_, first, run⟩ := Library.bind_ok_inv run
        obtain ⟨_, request, run⟩ := Library.bind_ok_inv run
        obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
        exact .reset chosen prepared view first request
      | Row at_ =>
        simp only [prepared] at run
        obtain ⟨found, read, run⟩ := Library.bind_ok_inv run
        cases found with
        | none => obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run; exact .gone chosen prepared read
        | some row =>
          simp only [lift, bind_ok] at run
          obtain ⟨⟨built, tos, hop_limit⟩, fields, run⟩ := Library.bind_ok_inv run
          simp only [uncurry_apply_pair] at run
          obtain ⟨_, request, last⟩ := Library.bind_ok_inv run
          split at fields
          · rename_i marked
            obtain ⟨_, own, fields⟩ := Library.bind_ok_inv fields
            obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj fields
            obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj last
            rw [← prepared]
            exact .row chosen prepared read (by rw [ite_eq_left marked]; exact own) request
          · rename_i plain
            obtain ⟨rfl, same⟩ := Library.ok_pair_inj fields
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
            obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj last
            rw [← prepared]
            exact .row chosen prepared read (ite_eq_right plain) request
  · intro run
    cases run with
    | quiet chosen => simp only [chosen, bind_ok, uncurry_apply_pair]
    | nothing chosen prepared => simp only [chosen, bind_ok, uncurry_apply_pair, prepared]
    | reset chosen prepared view first request =>
      simp only [chosen, bind_ok, uncurry_apply_pair, prepared, view, first, request]
    | gone chosen prepared read =>
      simp only [chosen, bind_ok, uncurry_apply_pair, prepared, read]
    | row chosen prepared read fields request =>
      split at fields
      · rename_i marked
        simp only [chosen, bind_ok, uncurry_apply_pair, prepared, read, lift, marked, ↓reduceIte,
          fields, request]
        rw [← prepared]
      · rename_i plain
        obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj fields
        simp only [chosen, bind_ok, uncurry_apply_pair, prepared, read, lift, plain, ↓reduceIte,
          request, Bool.false_eq_true]
        rw [← prepared]

/-- `prepare` answers alike, failures too, where `choose_len` does. -/
theorem Tcp.prepare_congr {a b : Tcp M Bf Rn Rw Ow} {now later : U64}
    (choose : Tcp.choose_len mem a now = Tcp.choose_len mem b later) :
    Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare mem a now =
      Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare mem b later := by
  rw [Tcp.layer_prepare_eq, Tcp.layer_prepare_eq, choose]

variable {mem}

/-- The tables `prepare` leaves are `choose_len`'s. -/
theorem PrepareRun.chosen_len {before after : Tcp M Bf Rn Rw Ow} {now : U64}
    {header : Option (fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit))}
    (run : PrepareRun mem before now header after) :
    ∃ offered, Tcp.choose_len mem before now = ok (offered, after) := by
  cases run with
  | quiet chosen => exact ⟨_, chosen⟩
  | nothing chosen => exact ⟨_, chosen⟩
  | reset chosen => exact ⟨_, chosen⟩
  | gone chosen => exact ⟨_, chosen⟩
  | row chosen => exact ⟨_, chosen⟩

/-- A header is given only for a length `choose_len` offered. -/
theorem PrepareRun.offered {before after : Tcp M Bf Rn Rw Ow} {now : U64}
    {header : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)}
    (run : PrepareRun mem before now (some header) after) :
    Tcp.choose_len mem before now = ok (some header.len, after) := by
  cases run with
  | reset chosen => exact chosen
  | row chosen => exact chosen

end TcpEffect
