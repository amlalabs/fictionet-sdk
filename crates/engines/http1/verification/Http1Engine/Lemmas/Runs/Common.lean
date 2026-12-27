import Http1Engine.Lemmas.Runs.ClientReport
import Http1Engine.Lemmas.Runs.Common.Exchanges
import Http1Engine.Lemmas.Rules.Client
import Http1Engine.Lemmas.LengthBody.Run
import Http1Engine.Effect.Proto.Decoder
import Http1Engine.Effect.Http1.Active
import Http1Engine.Effect.Http1.Unpark
import Http1Engine.Effect.Http1.RoomBelow
import Http1Engine.Effect.Http1.TakesCommand
import Http1Engine.Effect.Http1.AbandonResponse
import Http1Engine.Effect.Http1.StopBody
import Http1Engine.Effect.Http1.HalfClose
import Http1Engine.Effect.Http1.FinishClosure
import Http1Engine.Effect.Http1.HandOver
import Http1Engine.Effect.Http1.Insert
import Http1Engine.Effect.Http1.DropOldest
import Http1Engine.Effect.Http1.ExposeRequestFields
import Http1Engine.Effect.Http1.StartRequestBody
import Http1Engine.Effect.Http1.MayCloseLocally
import Http1Engine.Effect.Http1.Octets
import Http1Engine.Effect.Http1.EncodeResponse
import Http1Engine.Effect.Http1.EncodeRequest
import Http1Engine.Effect.Http1.FinishSending
import Http1Engine.Effect.Http1.SendData
import Http1Engine.Effect.Http1.SendEnd
import Http1Engine.Effect.Http1.StartResponse
import Http1Engine.Effect.Http1.ResumeAfterConnect
import Http1Engine.Effect.Http1.ContinueNow
import Http1Engine.Effect.Http1.SendError
import Http1Engine.Effect.Http1.Respond
import Http1Engine.Effect.Http1.ClientRequest
import Http1Engine.Effect.Http1.SendCloseDelimitedEnd
import Http1Engine.Effect.Http1.Process
import Http1Engine.Effect.Http1.Processed
import Http1Engine.Effect.Http1.ApplicationClose
import Http1Engine.Effect.Http1.Command

/-! # Common machinery for engine runs

Shared lemmas used by both the server and client engine run proofs, plus
re-exports of the decoder, exchange-table, and core/send effect modules. -/

open Aeneas Aeneas.Std Result fictionet_engine_http1 Http1Spec
open Http1EngineLengthBody (ok_eq_ok Ok Pushed olen octets_len octets_bytes tail_len room_spec
  emit_spec madeOf madeOf_pushed uadd_ok usub_ok)

namespace Http1EngineRuns

set_option autoImplicit false

/-! ## Trace append helpers -/

theorem server_new_inv_any {P : Usize} (ch : Choices) (b : Bool) (hP : 0 < P.val)
    (r : connection.Rules P) (h : connection.Rules.new P b = ok r) :
    Http1EngineRules.RulesInv ch r [] := by
  have hn := Http1EngineRules.rules_new_post h
  refine {
    pos := hP
    start := by rw [hn.start]; simpa using hP
    pend := by rw [hn.pending]; simp
    live := fun _ => {
      count := by rw [hn.pending]; simp [Http1EngineRules.finalCount, Http1EngineRules.recvCount]
      first := by rw [hn.first]; simp [Http1EngineRules.finalCount]
      next := by rw [hn.next_number]; simp [Http1EngineRules.recvCount]
      rows := fun k hk => by rw [hn.pending] at hk; simp at hk
      errors := by rw [hn.errors, hn.pending]; simp
      unrepeatable := by rw [hn.unrepeatable, hn.pending]; simp
      answered := fun j => by simp [ServerEvent.answered, Http1EngineRules.finalCount]
      lastClose := fun k hk => by rw [hn.pending] at hk; simp at hk
      lastDue := fun k hk => by rw [hn.pending] at hk; simp at hk
    }
    recvLt := fun _ _ _ _ h => by simp at h
    unique := fun _ _ _ _ _ _ _ h => by simp at h
    sentRecv := fun _ _ _ h => by simp at h
    procRecv := fun _ h => by simp at h
    finishProc := fun _ h => by simp at h
    contentRecv := fun _ h => by simp at h
    procReq := fun h => by rw [hn.stop_processing] at h; cases h
    open_ := fun _ => ⟨by simp, by simp [Http1EngineRules.NoEnd]⟩
  }

theorem serverTraceOk_snoc_of {ch : Choices} {p : Bool} {safe : Bytes → Bool}
    {log : List ServerEvent} {e : ServerEvent}
    (h1 : ServerTraceOk ch p safe log) (h2 : ServerStepOk ch p safe log e) :
    ServerTraceOk ch p safe (log ++ [e]) :=
  (serverTraceOk_snoc ch p safe log e).mpr ⟨h1, h2⟩

theorem serverTraceOk_snoc2_of {ch : Choices} {p : Bool} {safe : Bytes → Bool}
    {log : List ServerEvent} {e1 e2 : ServerEvent}
    (h0 : ServerTraceOk ch p safe log)
    (h1 : ServerStepOk ch p safe log e1)
    (h2 : ServerStepOk ch p safe (log ++ [e1]) e2) :
    ServerTraceOk ch p safe (log ++ [e1, e2]) := by
  have := serverTraceOk_snoc_of (serverTraceOk_snoc_of h0 h1) h2
  simpa [List.append_assoc] using this

theorem clientTraceOk_snoc_of {ch : Choices} {retry p : Bool}
    {log : List ClientEvent} {e : ClientEvent}
    (h1 : ClientTraceOk ch retry p log) (h2 : ClientStepOk ch retry p log e) :
    ClientTraceOk ch retry p (log ++ [e]) :=
  (clientTraceOk_snoc ch retry p log e).mpr ⟨h1, h2⟩

theorem clientTraceOk_snoc2_of {ch : Choices} {retry p : Bool}
    {log : List ClientEvent} {e1 e2 : ClientEvent}
    (h0 : ClientTraceOk ch retry p log)
    (h1 : ClientStepOk ch retry p log e1)
    (h2 : ClientStepOk ch retry p (log ++ [e1]) e2) :
    ClientTraceOk ch retry p (log ++ [e1, e2]) := by
  have := clientTraceOk_snoc_of (clientTraceOk_snoc_of h0 h1) h2
  simpa [List.append_assoc] using this

theorem client_half_close_spec {P : Usize} (ch : Choices) (retry : Bool)
    {r : connection.Rules P} {log : List ClientEvent}
    (hI : Http1EngineRules.ClientInv retry ch r log) (r' : connection.Rules P)
    (h : connection.Rules.half_close r = ok r') :
    Http1EngineRules.ClientInv retry ch r' log := by
  rw [Http1EngineRules.rules_half_close_eq, ok_eq_ok] at h
  subst h
  exact {
    pos := hI.pos
    start := hI.start
    pend := hI.pend
    live := fun a b => (hI.live a b).of_rows rfl rfl rfl rfl (fun _ => rfl)
    open_ := fun h => by cases h
    gate := fun _ h => by cases h
    gateOpen := hI.gateOpen
  }

/-! ## Method and slice helpers -/

theorem asked_of_askedOf (m : Slice U8) (asked : fictionet_proto_http1.http1.head.Asked)
    (h : Http1EngineRules.AskedOf (Http1Bridge.sb m) asked) :
    fictionet_proto_http1.http1.head.asked m = ok asked := by
  rw [Http1Bridge.Head.asked_spec]
  congr 1
  cases asked with
  | Head =>
    have hH : Http1Bridge.sb m = str "HEAD" := h.1.mp rfl
    simp [hH]
  | Connect =>
    have hC : Http1Bridge.sb m = str "CONNECT" := h.2.mp rfl
    have hne : str "CONNECT" ≠ str "HEAD" := by decide
    simp [hC, hne]
  | Other =>
    have nH : Http1Bridge.sb m ≠ str "HEAD" := fun e => by cases h.1.mpr e
    have nC : Http1Bridge.sb m ≠ str "CONNECT" := fun e => by cases h.2.mpr e
    simp [nH, nC]

theorem slice_of_bytes (m : Bytes) (hm : m.length ≤ Usize.max) :
    ∃ sl : Slice U8, Http1Bridge.sb sl = m := by
  let l : List U8 := m.map fun b =>
    U8.ofNatCore b.toNat (by have := b.toNat_lt; change b.toNat < 2 ^ 8; omega)
  have hl : l.length ≤ Usize.max := by simpa [l] using hm
  refine ⟨Slice.from l hl, ?_⟩
  unfold Http1Bridge.sb Http1ChunkLine.specBytes Http1ChunkLine.specByte
  rw [Slice.from_val]
  simp only [l, List.map_map]
  have hid : ((fun x : U8 => UInt8.ofNat x.val) ∘
      fun b : UInt8 => U8.ofNatCore b.toNat (by have := b.toNat_lt; change b.toNat < 2 ^ 8; omega)) =
      id := by
    funext b
    simp
  rw [hid, List.map_id]

end Http1EngineRuns
