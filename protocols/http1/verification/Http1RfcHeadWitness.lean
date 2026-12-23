import Http1RfcHeadFields
import Http1RfcFraming
import Http1RfcFieldWitness

/-! # Witnesses for the head-field theorems

One-line field sections for the theorems of `Http1RfcHeadFields`:
`host:a`, `transfer-encoding:chunked`, `upgrade:h2`, and `a:b` (no
Connection field), each one row over its octets as the lines scanner leaves
it, with the field section the recipient reads from it. The acceptance file
checks the theorems with them; nothing else imports this module. -/

open Aeneas Aeneas.Std Result
open fictionet_proto_http1
open Http1Spec Http1Spec.Ref

set_option autoImplicit false

namespace Http1Rfc.Witness

/-- The octets of `l`, as the spec reads them. -/
def spec (l : List U8) : Bytes := l.map (fun b : U8 => UInt8.ofNat b.val)

/-- Whether every octet of `l` is HTAB, SP, VCHAR or obs-text. -/
def cleanOf (l : List U8) : Bool := (spec l).all (fun x => isFieldVchar x || isWsp x)

/-- The row of a one-line section ending at `e`, as the lines scanner leaves it. -/
def oneRow (e : U32) (cl : Bool) : http1.lines.Row :=
  { http1.lines.Row.EMPTY with «end» := e, clean := cl }

/-- The row table holding one row. -/
def oneRows (row : http1.lines.Row) : Slice http1.lines.Row :=
  ⟨_, Aeneas.Data.ListN.ListN.fromList [row], by simp; scalar_tac⟩

theorem oneRows_val (row : http1.lines.Row) : (oneRows row).val = [row] :=
  Aeneas.Data.ListN.ListN.from_to_inverse

theorem oneRows_length (row : http1.lines.Row) : (1#usize).val ≤ (oneRows row).val.length := by
  rw [oneRows_val]; simp

theorem one_rows (l : List U8) (h : l.length ≤ Usize.max) (e : U32) (he : e.val = l.length) :
    ∀ k, k < (1#usize).val → ∃ row, (oneRows (oneRow e (cleanOf l))).val[k]? = some row ∧
      row.start.val ≤ row.end.val ∧ row.end.val ≤ (slice l h).val.length ∧ row.next.val = 0 ∧
      [spec l][k]? = some ((((slice l h).val.take row.end.val).drop row.start.val).map
        (fun b : U8 => UInt8.ofNat b.val)) ∧
      row.clean = ((((slice l h).val.take row.end.val).drop row.start.val).map
        (fun b : U8 => UInt8.ofNat b.val)).all (fun x => isFieldVchar x || isWsp x) := by
  intro k hk
  have hk0 : k = 0 := by simp at hk; omega
  subst hk0
  have hs : (oneRow e (cleanOf l)).start.val = 0 := by simp [oneRow, Http1BridgeLines.row_EMPTY_eq]
  have hen : (oneRow e (cleanOf l)).end.val = l.length := he
  have hnx : (oneRow e (cleanOf l)).next.val = 0 := by simp [oneRow, Http1BridgeLines.row_EMPTY_eq]
  have hseg : (((slice l h).val.take (oneRow e (cleanOf l)).end.val).drop
      (oneRow e (cleanOf l)).start.val).map (fun b : U8 => UInt8.ofNat b.val) = spec l := by
    rw [slice_val, hs, hen, List.take_length, List.drop_zero]
    rfl
  refine ⟨oneRow e (cleanOf l), by rw [oneRows_val]; rfl, by omega, by rw [slice_val]; omega,
    hnx, by rw [hseg]; rfl, by rw [hseg]; rfl⟩

theorem one_fit (l : List U8) (h : l.length < 65536) :
    ([spec l].map List.length).sum + [spec l].length ≤ Usize.max := by
  simp only [spec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_map,
    List.length_cons, List.length_nil]
  scalar_tac

/-! ## `host:a` -/

def hostL : List U8 := [104#u8, 111#u8, 115#u8, 116#u8, 58#u8, 97#u8]

theorem hostL_len : hostL.length ≤ Usize.max := by simp [hostL]; scalar_tac

def hostSec : Slice U8 := slice hostL hostL_len

def hostRows : Slice http1.lines.Row := oneRows (oneRow 6#u32 (cleanOf hostL))


def hostFields : List Field := [⟨[104, 111, 115, 116], [97]⟩]

theorem host_section : RecvFieldSection strictChoices true false [spec hostL] hostFields :=
  (recvFieldSection_strict_iff strictChoices strict_lines true _ _).mpr (by decide)

theorem host_ok_11 : HostOk ⟨(1#u8).val, (1#u8).val⟩ hostFields := by
  have h1 : (1#u8).val = 1 := by simp
  rw [h1]
  exact (hostOkB_iff _ _).mp (by decide +kernel)

/-! ## `transfer-encoding:chunked` -/

def teL : List U8 := [116#u8, 114#u8, 97#u8, 110#u8, 115#u8, 102#u8, 101#u8, 114#u8, 45#u8,
  101#u8, 110#u8, 99#u8, 111#u8, 100#u8, 105#u8, 110#u8, 103#u8, 58#u8, 99#u8, 104#u8, 117#u8,
  110#u8, 107#u8, 101#u8, 100#u8]

theorem teL_len : teL.length ≤ Usize.max := by simp [teL]; scalar_tac

def teSec : Slice U8 := slice teL teL_len

def teRows : Slice http1.lines.Row := oneRows (oneRow 25#u32 (cleanOf teL))



def chunkedB : Bytes := [99, 104, 117, 110, 107, 101, 100]

def teFields : List Field :=
  [⟨[116, 114, 97, 110, 115, 102, 101, 114, 45, 101, 110, 99, 111, 100, 105, 110, 103], chunkedB⟩]

theorem te_section : RecvFieldSection strictChoices true false [spec teL] teFields :=
  (recvFieldSection_strict_iff strictChoices strict_lines true _ _).mpr (by decide)

theorem te_combined : combinedValue teFields (str "Transfer-Encoding") = some chunkedB := by
  decide +kernel

theorem te_value : ∃ tcs, TransferEncodingValue chunkedB tcs := by
  have h : (parseTransferEncoding chunkedB).isSome = true := by decide
  obtain ⟨tcs, ht⟩ := Option.isSome_iff_exists.mp h
  exact ⟨tcs, (parseTransferEncoding_iff _ _).mp ht⟩

/-- What a broken `field::transfer_encoding` reports: no valid value. -/
def noCodings : http1.field.TransferEncoding :=
  { valid := false, chunked_final := false, count := 0#usize, chunked := 0#usize,
    chunked_params := false, compression_params := false }

/-! ## `upgrade:h2` -/

def upL : List U8 := [117#u8, 112#u8, 103#u8, 114#u8, 97#u8, 100#u8, 101#u8, 58#u8, 104#u8, 50#u8]

theorem upL_len : upL.length ≤ Usize.max := by simp [upL]; scalar_tac

def upSec : Slice U8 := slice upL upL_len

def upRows : Slice http1.lines.Row := oneRows (oneRow 10#u32 (cleanOf upL))



def h2B : Bytes := [104, 50]

def upFields : List Field := [⟨[117, 112, 103, 114, 97, 100, 101], h2B⟩]

theorem up_section : RecvFieldSection strictChoices true false [spec upL] upFields :=
  (recvFieldSection_strict_iff strictChoices strict_lines true _ _).mpr (by decide)

theorem up_combined : combinedValue upFields (str "Upgrade") = some h2B := by decide +kernel

theorem up_value : UpgradeValue h2B [h2B] := (parseUpgrade_iff _ _).mp (by decide)

/-! ## `a:b`: no Connection field -/

def abL : List U8 := [97#u8, 58#u8, 98#u8]

theorem abL_len : abL.length ≤ Usize.max := by simp [abL]; scalar_tac

def abSec : Slice U8 := slice abL abL_len

def abRows : Slice http1.lines.Row := oneRows (oneRow 3#u32 (cleanOf abL))


def abFields : List Field := [⟨[97], [98]⟩]

theorem ab_section : RecvFieldSection strictChoices true false [spec abL] abFields :=
  (recvFieldSection_strict_iff strictChoices strict_lines true _ _).mpr (by decide)

theorem ab_no_connection : combinedValue abFields (str "Connection") = none := by decide +kernel

theorem ab_no_expect : combinedValue abFields (str "Expect") = none := by decide +kernel

theorem ab_no_cl : combinedValue abFields (str "Content-Length") = none := by decide +kernel

/-- A request with neither Transfer-Encoding nor Content-Length has no body
(RFC 9112 6.3 item 7). -/
theorem ab_framing : framingF strictChoices ⟨true, [], 200, abFields⟩ = .ok .none := by
  decide +kernel

/-- The strict choices, with keep-alive from an HTTP/1.0 peer honored. -/
def keepChoices : Choices := { strictChoices with honorKeepAlive := true }

theorem keep_lines : StrictLines keepChoices := ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem ab_section_keep : RecvFieldSection keepChoices true false [spec abL] abFields :=
  (recvFieldSection_strict_iff keepChoices keep_lines true _ _).mpr (by decide)

theorem ab_persists : persists keepChoices ⟨(1#u8).val, (1#u8).val⟩ abFields := by
  have h1 : (1#u8).val = 1 := by simp
  rw [h1]
  exact (persistsB_iff _ _ _).mp (by decide +kernel)

/-- What a broken `head::framing` reports: an invalid Content-Length. -/
def badFramed : http1.head.Framed :=
  { kind := .Err .InvalidContentLength, exceeds := false, codings := 0#usize, unknown := false,
    chunked_params := false, chunked := 0#usize, compression_params := false }

/-! ## A response with no length fields -/

/-- The method of the request answered, empty: neither HEAD nor CONNECT. -/
def noMethod : Slice U8 := slice [] (by simp)

/-- A response with neither Transfer-Encoding nor Content-Length runs until
the close (RFC 9112 6.3 item 8): `head::framing` on the `a:b` section says so. -/
theorem ab_response_kind (out : http1.head.Section) (rows' : Slice http1.lines.Row)
    (hsec : http1.head.field_section abSec abRows 1#usize = ok (out, rows'))
    (framed : http1.head.Framed)
    (hf : http1.head.framing abSec rows' out false false 65536#u64 = ok framed) :
    framed.kind = .Ok .UntilClose ∧ framed.exceeds = false := by
  have hplain : (([] : Bytes) == str "HEAD" || isInformational 200 || (200 : Nat) == 204 ||
      (200 : Nat) == 304) = false ∧ (([] : Bytes) == str "CONNECT" && isSuccessful 200) = false :=
    by decide
  obtain ⟨out2, rows2, hsec2, hall⟩ := framing_recv abSec abRows 1#usize strictChoices
    strict_lines rfl rfl rfl true [spec abL] (oneRows_length _) (by decide) rfl
    (one_rows abL abL_len 3#u32 (by simp [abL])) (one_fit abL (by simp [abL])) 65536#u64 false [] 200
    (fun _ => hplain)
  rw [hsec] at hsec2
  simp only [ok.injEq, Prod.mk.injEq] at hsec2
  obtain ⟨rfl, rfl⟩ := hsec2
  obtain ⟨framed2, hf2, hag⟩ := hall abFields ab_section
  rw [hf] at hf2
  simp only [ok.injEq] at hf2
  subst hf2
  have hfr : framingF strictChoices ⟨false, [], 200, abFields⟩ = .ok (.untilClose []) := by
    decide +kernel
  have := hag _ ((framingF_iff _ _ _).mpr hfr.symm)
  cases hk : framed.kind with
  | Err e => rw [hk] at this; exact absurd this (by simp)
  | Ok k =>
    rw [hk] at this
    obtain ⟨h1, h2⟩ := this
    cases he : framed.exceeds with
    | true => obtain ⟨n, hn, -⟩ := h1 he; cases hn
    | false =>
      have h3 := h2 he
      cases k <;> simp_all

/-- A 204 response has no body, whatever its fields (RFC 9112 6.3 item 1). -/
theorem no_content_framing :
    Framing strictChoices ⟨false, noMethod.val.map (fun b : U8 => UInt8.ofNat b.val),
      (204#u16).val, abFields⟩ (.ok .none) := by
  rw [show noMethod.val = [] from slice_val _ _, framingF_iff]
  decide +kernel

end Http1Rfc.Witness
