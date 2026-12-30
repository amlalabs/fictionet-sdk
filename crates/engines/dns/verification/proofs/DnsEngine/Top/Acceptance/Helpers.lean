import DnsEngine.Effect.DnsMessage.ScratchNew
import DnsEngine.Top.Acceptance.Fixtures

open Aeneas Aeneas.Std Result fictionet_engine_dns
open fictionet_core.addresses

namespace DnsEngineAcceptance

/-! ## Helper lemmas for witnesses and refutations -/

/-- A scratch table with no chains: the one `Scratch::new` makes. -/
def emptyScratch : fictionet_proto_dns.dns_message.Scratch := DnsEffect.DnsMessage.scratchNew

def rootNameBytes : Array U8 255#usize := Array.repeat 255#usize 0#u8

/-- The question for the root, A, IN. -/
def rootQuestion : Question :=
  DnsBuild.question { names.Name.ROOT with len := 1#u8, wire := rootNameBytes } (qtype := 1#u16)
    (qclass := 1#u16)

/-- 600 zero octets. -/
def zeros600 : Slice U8 := sl (List.replicate 600 0#u8) (by rw [List.length_replicate]; scalar_tac)

theorem zeros600_val : zeros600.val = List.replicate 600 0#u8 := sl_val _ _

theorem zeros600_len : zeros600.length = 600 := by
  show zeros600.val.length = 600
  rw [zeros600_val, List.length_replicate]

theorem zeros600_max : zeros600.length + 65600 ≤ Usize.max := by
  rw [zeros600_len]; scalar_tac

/-- 600 octets are more than a UDP request without a learned payload size may carry. -/
theorem zeros600_not_fits :
    ¬ Dns.UdpRequestFits none
      ((zeros600.val.map (fun b : Std.U8 => UInt8.ofBitVec b.bv)).take (600#usize).val) := by
  have hl : ((List.replicate 600 0#u8).map (fun b : Std.U8 => UInt8.ofBitVec b.bv)).take
      (600#usize).val = ((List.replicate 600 0#u8).map (fun b : Std.U8 => UInt8.ofBitVec b.bv)).take
      600 := rfl
  rw [zeros600_val, hl]
  unfold Dns.UdpRequestFits
  rintro (h | ⟨n, hn, -⟩)
  · rw [List.length_take, List.length_map, List.length_replicate] at h
    omega
  · cases hn

/-- A standard query (OPCODE 0, RD) with two questions for the root, A, IN. -/
def multiQdBytes : List U8 :=
  [0x12#u8, 0x34#u8, 0x01#u8, 0x00#u8, 0x00#u8, 0x02#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8,
   0#u8, 0#u8, 1#u8, 0#u8, 1#u8,
   0#u8, 0#u8, 1#u8, 0#u8, 1#u8]

def multiQdSl : Slice U8 := sl multiQdBytes (by simp [multiQdBytes]; scalar_tac)

def multiQdMsg : Dns.Message where
  header := Dns.decodeHeader (multiQdBytes.map (fun b : U8 => UInt8.ofBitVec b.bv))
  question := [sampleDnsQ1, sampleDnsQ1]
  answer := []
  authority := []
  additional := []

/-- `d` is `.ok t`, as a test the kernel can run. -/
def okIs {ε α : Type} [DecidableEq α] (d : Except ε α) (t : α) : Bool :=
  match d with
  | .ok m => decide (m = t)
  | .error _ => false

theorem of_okIs {ε α : Type} [DecidableEq α] {d : Except ε α} {t : α} (h : okIs d t = true) :
    d = .ok t := by
  unfold okIs at h
  split at h <;> simp_all

theorem multiQd_decode :
    Dns.decode (multiQdSl.val.map (fun b : U8 => UInt8.ofBitVec b.bv)) = .ok multiQdMsg := by
  rw [show multiQdSl.val = multiQdBytes from sl_val _ _]
  exact of_okIs (by decide +kernel)

theorem exLowerN_valid : Dns.Name.Valid exLowerN :=
  ⟨by simp [exLowerN, Dns.Label.Valid], by decide⟩

theorem exUpperN_valid : Dns.Name.Valid exUpperN :=
  ⟨by simp [exUpperN, Dns.Label.Valid], by decide⟩

theorem wwwExN_valid : Dns.Name.Valid wwwExN :=
  ⟨by simp [wwwExN, Dns.Label.Valid], by decide⟩

/-- A responder with every arena a slice: no zones, a stage of 512 octets and
two section rows, offering 512 octets over UDP. -/
noncomputable def sliceServer : responder.Server Unit (Slice responder.ZoneRow) (Slice responder.RecordRow)
    (Slice responder.BlockedRow) (Slice U8) (Slice U8) (Slice fictionet_proto_dns.dns_message.Record) :=
  DnsBuild.server
    (DnsBuild.arenas (sl []) (sl []) (sl []) (sl [])
      (sl (List.replicate 512 0#u8) (by rw [List.length_replicate]; scalar_tac))
      (sl [fictionet_proto_dns.dns_message.Record.EMPTY, fictionet_proto_dns.dns_message.Record.EMPTY] (by simp; scalar_tac)))
    emptyScratch

theorem sliceServer_stage_len : sliceServer.arenas.stage.val.length = 512 := by
  show (sl (List.replicate 512 0#u8) _).val.length = 512
  rw [sl_val, List.length_replicate]

theorem sliceServer_sections_len : sliceServer.arenas.sections.val.length = 2 := by
  show (sl [fictionet_proto_dns.dns_message.Record.EMPTY, fictionet_proto_dns.dns_message.Record.EMPTY] _).val.length = 2
  rw [sl_val]; simp

theorem sliceServer_stage : ∃ s, DnsBuild.sliceRef.as_ref sliceServer.arenas.stage = ok s ∧
    1 ≤ s.length ∧ s.length + 65600 ≤ Usize.max := by
  refine ⟨sliceServer.arenas.stage, rfl, ?_, ?_⟩
  · show 1 ≤ sliceServer.arenas.stage.val.length
    rw [sliceServer_stage_len]; omega
  · show sliceServer.arenas.stage.val.length + 65600 ≤ Usize.max
    rw [sliceServer_stage_len]; scalar_tac

theorem sliceServer_sections : ∃ s, DnsBuild.sliceRef.as_ref sliceServer.arenas.sections =
    ok s ∧ 1 ≤ s.length := by
  refine ⟨sliceServer.arenas.sections, rfl, ?_⟩
  show 1 ≤ sliceServer.arenas.sections.val.length
  rw [sliceServer_sections_len]; omega

theorem multiQdSl_max : multiQdSl.val.length + 65600 ≤ Usize.max := by
  rw [show multiQdSl.val = multiQdBytes from sl_val _ _]; simp [multiQdBytes]; scalar_tac

theorem multiQdMsg_qr : multiQdMsg.header.qr = false := by decide +kernel

theorem multiQdMsg_overflow : Dns.StandardQuestionOverflow multiQdMsg := by
  unfold Dns.StandardQuestionOverflow
  decide +kernel

end DnsEngineAcceptance
