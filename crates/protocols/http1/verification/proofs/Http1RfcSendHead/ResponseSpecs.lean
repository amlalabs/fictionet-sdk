import Http1RfcHeadFields
import Http1RfcSendBody

/-! # Sole-owner specs for `send.rs` response head checks -/

open Aeneas Aeneas.Std Result
open fictionet_proto_http1 fictionet_codec
open Http1Rfc.SendBody (bind_ok_iff)

set_option autoImplicit false

namespace Http1Rfc.SendHead

variable {K : Type}

theorem headers_new_eq (bytes : Slice U8) (rows : Slice http1.lines.Row) (count : Usize)
    (sec : http1.head.Section) :
    http1.send.Headers.new bytes rows count sec = ok ⟨bytes, rows, count, sec⟩ := rfl

theorem headers_lines_eq (h : http1.send.Headers) (known : U8) :
    http1.send.Headers.lines h known = http1.head.lines_of h.section known := rfl

theorem response_head_true {L : Usize} (inst : http1.send.Knowledge K) (k : K)
    (ctx : http1.send.ServerSendCtx) (hd : http1.send.Headers) (names : http1.send.Names L)
    (v : http1.start.Version) (s : U16) (kind : http1.head.BodyKind)
    (h : http1.send.response_head inst k ctx hd names (v, s) kind = ok true) :
    http1.send.fields_ok hd = ok true ∧ http1.send.repeats inst k hd names = ok true ∧
      http1.send.response_codings ctx hd v s = ok true ∧
      http1.send.response_length ctx hd s = ok true ∧
      http1.send.response_body ctx s kind = ok true ∧
      http1.send.response_upgrade inst k ctx hd s = ok true ∧
      http1.send.response_connection inst k ctx hd s = ok true ∧
      http1.send.response_dates ctx hd s = ok true := by
  unfold http1.send.response_head at h
  obtain ⟨b, -, h⟩ := bind_ok_iff.mp h
  obtain ⟨b1, -, h⟩ := bind_ok_iff.mp h
  obtain ⟨b2, -, h⟩ := bind_ok_iff.mp h
  split at h
  · obtain ⟨b3, h3, h⟩ := bind_ok_iff.mp h
    obtain ⟨b4, h4, h⟩ := bind_ok_iff.mp h
    split at h
    · simp at h
    · rename_i hb34
      obtain ⟨b5, -, h⟩ := bind_ok_iff.mp h
      split at h
      · simp at h
      · obtain ⟨b6, h6, h⟩ := bind_ok_iff.mp h
        obtain ⟨b7, h7, h⟩ := bind_ok_iff.mp h
        obtain ⟨b8, h8, h⟩ := bind_ok_iff.mp h
        obtain ⟨b9, h9, h⟩ := bind_ok_iff.mp h
        obtain ⟨b10, h10, h⟩ := bind_ok_iff.mp h
        obtain ⟨b11, h11, h⟩ := bind_ok_iff.mp h
        simp only [ok.injEq, Bool.and_eq_true] at h
        obtain ⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := h
        have hb3 : b3 = true := by cases b3 <;> simp_all
        have hb4 : b4 = true := by cases b4 <;> simp_all
        subst hb3 hb4
        exact ⟨h3, h4, h6, h7, h8, h9, h10, h11⟩
  · simp at h

theorem response_connection_true (inst : http1.send.Knowledge K) (k : K)
    (ctx : http1.send.ServerSendCtx) (hd : http1.send.Headers) (s : U16) (close : Bool)
    (hclose : http1.send.Headers.option hd
      (Array.to_slice (Array.make 5#usize [99#u8, 108#u8, 111#u8, 115#u8, 101#u8])) = ok close)
    (h : http1.send.response_connection inst k ctx hd s = ok true) :
    http1.send.connection_options inst k hd = ok true ∧
      (close = true → ctx.closes = true) ∧
      (ctx.persistent = false → 200 ≤ s.val → close = true) := by
  unfold http1.send.response_connection at h
  simp only [lift, bind_ok] at h
  obtain ⟨i, -, h⟩ := bind_ok_iff.mp h
  obtain ⟨b, -, h⟩ := bind_ok_iff.mp h
  split at h
  · simp at h
  · obtain ⟨b1, h1, h⟩ := bind_ok_iff.mp h
    split at h
    · rename_i hb1
      subst hb1
      rw [hclose, bind_ok] at h
      split at h
      · simp at h
      · rename_i hp
        split at h
        · simp at h
        · rename_i hc
          refine ⟨h1, fun hct => ?_, fun hpe hs => ?_⟩
          · subst hct
            simpa using hc
          · cases close
            · exfalso
              have h200 : ¬ (s < 200#u16) := by scalar_tac
              apply hp
              simp [hpe, h200]
            · rfl
    · simp at h

theorem response_codings_empty_sec (ctx : http1.send.ServerSendCtx) (hd : http1.send.Headers)
    (v : http1.start.Version) (s : U16)
    (hsec : hd.section = http1.head.Section.EMPTY)
    (hcomb : ∀ nm, http1.send.Headers.combined hd nm = ok none) :
    http1.send.response_codings ctx hd v s = ok true := by
  unfold http1.send.response_codings
  have hcl : http1.head.lines_of http1.head.Section.EMPTY http1.field.CONTENT_LENGTH = ok 0#usize :=
    Http1Bridge.Head.lines_of_EMPTY _ (by rw [Http1Bridge.Field.CONTENT_LENGTH_val]; decide)
  simp only [headers_lines_eq, hsec, hcl, hcomb, bind_ok, lift]
  simp [Http1Bridge.exact_spec]

theorem response_length_empty_sec (ctx : http1.send.ServerSendCtx) (hd : http1.send.Headers)
    (s : U16) (hsec : hd.section = http1.head.Section.EMPTY)
    (hcomb : ∀ nm, http1.send.Headers.combined hd nm = ok none)
    (hget : ctx.get_length = none ∨ s = 100#u16) :
    http1.send.response_length ctx hd s = ok true := by
  unfold http1.send.response_length
  have hcl : http1.head.lines_of http1.head.Section.EMPTY http1.field.CONTENT_LENGTH = ok 0#usize :=
    Http1Bridge.Head.lines_of_EMPTY _ (by rw [Http1Bridge.Field.CONTENT_LENGTH_val]; decide)
  simp only [headers_lines_eq, hsec, hcl, hcomb, bind_ok, lift]
  rcases hget with h | h <;> simp (config := { decide := true }) [h, Http1Bridge.exact_spec]

theorem response_body_empty_ok (ctx : http1.send.ServerSendCtx) (s : U16)
    (kind : http1.head.BodyKind)
    (h : (s = 200#u16 ∧ kind = .UntilClose ∧ ctx.method.val = [71#u8, 69#u8, 84#u8] ∧
      ctx.closes = true) ∨ (s = 100#u16 ∧ kind = .None)) :
    http1.send.response_body ctx s kind = ok true := by
  unfold http1.send.response_body
  rcases h with ⟨rfl, rfl, hm, hc⟩ | ⟨rfl, rfl⟩
  · simp [Http1Bridge.exact_spec, hm, hc, lift]
  · simp (config := { decide := true }) [Http1Bridge.exact_spec, lift]

theorem response_upgrade_empty_sec (inst : http1.send.Knowledge K) (k : K)
    (ctx : http1.send.ServerSendCtx) (hd : http1.send.Headers) (s : U16)
    (hcomb : ∀ nm, http1.send.Headers.combined hd nm = ok none)
    (hs : s = 200#u16 ∨ s = 100#u16) :
    http1.send.response_upgrade inst k ctx hd s = ok true := by
  unfold http1.send.response_upgrade
  simp only [hcomb, bind_ok, lift]
  rcases hs with rfl | rfl <;> simp (config := { decide := true })

theorem response_dates_empty_sec (ctx : http1.send.ServerSendCtx) (hd : http1.send.Headers)
    (s : U16) (hcnt : ∀ nm, http1.send.Headers.count_of hd nm = ok 0#usize)
    (hdeq : s = 100#u16 → ∀ now, http1.send.dates_equal hd now = ok true)
    (hs : (s = 200#u16 ∧ ctx.has_clock = false ∧ ctx.clock_now = none) ∨ s = 100#u16) :
    http1.send.response_dates ctx hd s = ok true := by
  unfold http1.send.response_dates
  simp only [hcnt, bind_ok, lift]
  rcases hs with ⟨rfl, hc, hn⟩ | rfl
  · simp [hc, hn]
  · cases ctx.clock_now <;> simp (config := { decide := true }) [hdeq rfl]

theorem response_connection_empty_sec (inst : http1.send.Knowledge K) (k : K)
    (ctx : http1.send.ServerSendCtx) (hd : http1.send.Headers) (s : U16)
    (hsec : hd.section = http1.head.Section.EMPTY)
    (hopt : ∀ nm, http1.send.Headers.option hd nm = ok false)
    (hco : http1.send.connection_options inst k hd = ok true)
    (hs : (s = 200#u16 ∧ ctx.persistent = true ∧ ctx.before_content_read = false) ∨ s = 100#u16) :
    http1.send.response_connection inst k ctx hd s = ok true := by
  unfold http1.send.response_connection
  have hup : http1.head.lines_of http1.head.Section.EMPTY http1.field.UPGRADE = ok 0#usize :=
    Http1Bridge.Head.lines_of_EMPTY _ (by rw [Http1Bridge.Field.UPGRADE_val]; decide)
  simp only [headers_lines_eq, hsec, hup, hopt, hco, bind_ok, lift]
  rcases hs with ⟨rfl, hp, hbcr⟩ | rfl
  · simp [hp, hbcr]
  · simp (config := { decide := true })

/-- When a head passes the other checks, `send::response_head` answers what the
check of its connection answers. -/
theorem response_head_connection {L : Usize} (inst : http1.send.Knowledge K) (k : K)
    (ctx : http1.send.ServerSendCtx) (hd : http1.send.Headers) (names : http1.send.Names L)
    (v : http1.start.Version) (s : U16) (kind : http1.head.BodyKind)
    (hv : v = http1.start.Version.HTTP_11)
    (hver : 200 ≤ s.val ∨ http1.start.Version.at_least_11 ctx.request_version = ok true)
    (hfo : http1.send.fields_ok hd = ok true)
    (hrep : http1.send.repeats inst k hd names = ok true)
    (hcod : http1.send.response_codings ctx hd v s = ok true)
    (hlen : http1.send.response_length ctx hd s = ok true)
    (hbody : http1.send.response_body ctx s kind = ok true)
    (hupg : http1.send.response_upgrade inst k ctx hd s = ok true)
    (hdate : http1.send.response_dates ctx hd s = ok true) :
    http1.send.response_head inst k ctx hd names (v, s) kind =
      http1.send.response_connection inst k ctx hd s := by
  subst hv
  have heq : http1.start.Version.Insts.CoreCmpPartialEqVersion.eq http1.start.Version.HTTP_11
      http1.start.Version.HTTP_11 = ok true := by
    rw [Http1Bridge.version_eq_spec, Http1Bridge.version_HTTP_11_eq]
    rfl
  unfold http1.send.response_head
  rcases hver with hver | hver
  · simp [heq, Http1Bridge.is_10_spec, Http1Bridge.at_least_11_spec, hfo, hrep, hver, hcod, hlen,
      hbody, hupg, hdate]
  · simp [heq, Http1Bridge.is_10_spec, hfo, hrep, hver, hcod, hlen, hbody, hupg, hdate]

end Http1Rfc.SendHead
