import FictionetLayerTcp.Groups.quoted_ends_loop
import CoreProofs.Lemmas.Loop.For
import Library

/-! Each round reads one source byte and one destination byte from the
quoted IPv6 header. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

abbrev QuotedAddresses := Array U8 16#usize × Array U8 16#usize

inductive QuotedEndsStep (original : Slice U8) (i : Usize) (current : QuotedAddresses) :
    QuotedAddresses → Prop
  | copy {sourceIndex destinationIndex : Usize} {sourceByte destinationByte : U8}
      {source destination : Array U8 16#usize}
      (source_index : 8#usize + i = ok sourceIndex)
      (source_read : Slice.index_usize original sourceIndex = ok sourceByte)
      (source_copy : Array.update current.fst i sourceByte = ok source)
      (destination_index : 24#usize + i = ok destinationIndex)
      (destination_read : Slice.index_usize original destinationIndex = ok destinationByte)
      (destination_copy : Array.update current.snd i destinationByte = ok destination) :
      QuotedEndsStep original i current (source, destination)

abbrev QuotedEndsLoopRun (original : Slice U8) (start : Usize) (initial out : QuotedAddresses) :
    Prop :=
  Loop.LoopFold 16#usize (QuotedEndsStep original) start initial out

theorem quoted_ends_loop_effect (original : Slice U8) (at_ : Usize)
    (initial out : QuotedAddresses) :
    quoted_ends_loop original initial.fst initial.snd at_ = ok out ↔
      QuotedEndsLoopRun original at_ initial out := by
  refine Loop.loopFold_iff
    (fun current index => quoted_ends_loop original current.fst current.snd index)
    16#usize (QuotedEndsStep original) ?_ ?_ at_ initial out
  · intro current i result past
    conv_lhs => rw [quoted_ends_loop]
    simp only [show ¬ (i < 16#usize) from past, ↓reduceIte, Result.ok.injEq, Prod.eta, eq_comm]
  · intro current i next result below inc
    conv_lhs => rw [quoted_ends_loop]
    simp only [show i < 16#usize from below, ↓reduceIte]
    constructor
    · intro run
      obtain ⟨sourceIndex, indexSource, run⟩ := Library.bind_ok_inv run
      obtain ⟨sourceByte, readSource, run⟩ := Library.bind_ok_inv run
      obtain ⟨source, copySource, run⟩ := Library.bind_ok_inv run
      obtain ⟨destinationIndex, indexDestination, run⟩ := Library.bind_ok_inv run
      obtain ⟨destinationByte, readDestination, run⟩ := Library.bind_ok_inv run
      obtain ⟨destination, copyDestination, run⟩ := Library.bind_ok_inv run
      rw [inc, bind_ok] at run
      exact ⟨(source, destination), .copy (source_index := indexSource)
        (source_read := readSource) (source_copy := copySource) (destination_index := indexDestination)
        (destination_read := readDestination) (destination_copy := copyDestination), run⟩
    · rintro ⟨_, step, rest⟩
      cases step with
      | copy indexSource readSource copySource indexDestination readDestination copyDestination =>
        rw [indexSource, bind_ok, readSource, bind_ok, copySource, bind_ok,
          indexDestination, bind_ok, readDestination, bind_ok, copyDestination, bind_ok, inc, bind_ok]
        exact rest

end TcpEffect
