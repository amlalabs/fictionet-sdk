module

public import HttpsigProofs.Lemmas.Framing
public import HttpsigProofs.Lemmas.BareWork
import all FictionetProtoHttpsig.Groups.sf_Reader_key_loop
import all FictionetProtoHttpsig.Groups.sf_Reader_peek
import all FictionetProtoHttpsig.Groups.sf_key_start
import all FictionetProtoHttpsig.Groups.sf_lower

@[expose] public section

open Aeneas Aeneas.Std Result
open fictionet_proto_httpsig

namespace HttpsigInterface

/-- Visits to scanner guards, in cursor order. A skipped interval can contain
    delimiters or octets that the caller never examines after an early return. -/
inductive ReaderScanRun (input : Slice U8) : Nat → Nat → Nat → Prop where
  | skipped (forward : first ≤ last) : ReaderScanRun input first last 0
  | guard : ReaderScanRun input atByte atByte 1
  | spaces (run : sf.Reader.spaces reader input = .ok next)
      (counted : prefixScanWork StructuredFields.sp (input.val.drop reader.at.val) =
        next.at.val - reader.at.val + 1) :
      ReaderScanRun input reader.at.val next.at.val
        (prefixScanWork StructuredFields.sp (input.val.drop reader.at.val))
  | ows (run : sf.Reader.ows reader input = .ok next)
      (counted : prefixScanWork StructuredFields.ows (input.val.drop reader.at.val) =
        next.at.val - reader.at.val + 1) :
      ReaderScanRun input reader.at.val next.at.val
        (prefixScanWork StructuredFields.ows (input.val.drop reader.at.val))
  | keyRejected (run : sf.Reader.key reader input = .ok (.Err .Syntax, reader)) :
      ReaderScanRun input reader.at.val reader.at.val 1
  | keyAccepted (run : sf.Reader.key reader input = .ok (.Ok span, { reader with «at» := stop }))
      (loop : sf.Reader.key_loop reader.at reader.used input = .ok stop)
      (counted : prefixScanWork StructuredFields.keyChar (input.val.drop reader.at.val) =
        stop.val - reader.at.val + 1) :
      ReaderScanRun input reader.at.val stop.val
        (1 + prefixScanWork StructuredFields.keyChar (input.val.drop reader.at.val))
  | bare (run : BareRunWork input reader result next visits) :
      ReaderScanRun input reader.at.val next.at.val visits
  | sequence (left : ReaderScanRun input first middle before)
      (right : ReaderScanRun input middle last after) :
      ReaderScanRun input first last (before + after)

/-- The first key test and, if it succeeds, the complete translated Key scan. -/
inductive KeyScanRun (input : Slice U8) (reader : sf.Reader) :
    core.result.Result sf.Span sf.Error → sf.Reader → Nat → Prop where
  | rejected (run : sf.Reader.key reader input = .ok (.Err .Syntax, reader)) :
      KeyScanRun input reader (.Err .Syntax) reader 1
  | accepted (run : sf.Reader.key reader input = .ok (.Ok span, { reader with «at» := stop }))
      (loop : sf.Reader.key_loop reader.at reader.used input = .ok stop)
      (forward : reader.at.val ≤ stop.val)
      (counted : prefixScanWork StructuredFields.keyChar (input.val.drop reader.at.val) =
        stop.val - reader.at.val + 1) :
      KeyScanRun input reader (.Ok span) { reader with «at» := stop }
        (1 + prefixScanWork StructuredFields.keyChar (input.val.drop reader.at.val))

theorem key_scan_run (input : Slice U8) (reader next : sf.Reader)
    (run : sf.Reader.key reader input = .ok (result, next)) :
    ∃ visits, KeyScanRun input reader result next visits := by
  have exec := run
  simp only [sf.Reader.key, sf.Reader.peek, byte_from_drop, sf.key_start, sf.lower, bind_ok] at exec
  split at exec
  · obtain ⟨stop, loop, position, _, counted, _⟩ := key_loop_work input reader
    simp only [loop, bind_ok, Result.ok.injEq, Prod.mk.injEq] at exec
    obtain ⟨rfl, rfl⟩ := exec
    exact ⟨_, .accepted run loop (by omega) counted⟩
  · simp only [Result.ok.injEq, Prod.mk.injEq] at exec
    obtain ⟨rfl, rfl⟩ := exec
    exact ⟨1, .rejected run⟩

theorem KeyScanRun.budget (trace : KeyScanRun input reader result next visits) :
    reader.at.val ≤ next.at.val ∧ visits ≤ next.at.val - reader.at.val + 2 := by
  cases trace with
  | rejected => simp
  | accepted _ _ forward counted =>
    exact ⟨forward, by simp only [counted]; omega⟩

structure SpacesScanRun (input : Slice U8) (reader next : sf.Reader) : Prop where
  run : sf.Reader.spaces reader input = .ok next
  forward : reader.at.val ≤ next.at.val
  bound : next.at.val ≤ input.val.length
  counted : prefixScanWork StructuredFields.sp (input.val.drop reader.at.val) =
    next.at.val - reader.at.val + 1

theorem spaces_scan_run (run : sf.Reader.spaces reader input = .ok next)
    (inside : reader.at.val ≤ input.val.length) : SpacesScanRun input reader next := by
  obtain ⟨stop, exec, _, forward, bound, _, _, counted⟩ := spaces_refines_with_work reader input inside
  rw [run] at exec
  have same := Result.ok_injective exec
  subst stop
  exact ⟨run, forward, bound, counted⟩

structure OwsScanRun (input : Slice U8) (reader next : sf.Reader) : Prop where
  run : sf.Reader.ows reader input = .ok next
  forward : reader.at.val ≤ next.at.val
  bound : next.at.val ≤ input.val.length
  counted : prefixScanWork StructuredFields.ows (input.val.drop reader.at.val) =
    next.at.val - reader.at.val + 1

theorem ows_scan_run (run : sf.Reader.ows reader input = .ok next)
    (inside : reader.at.val ≤ input.val.length) : OwsScanRun input reader next := by
  obtain ⟨stop, exec, _, forward, bound, _, _, counted⟩ := ows_refines_with_work reader input inside
  rw [run] at exec
  have same := Result.ok_injective exec
  subst stop
  exact ⟨run, forward, bound, counted⟩

end HttpsigInterface
