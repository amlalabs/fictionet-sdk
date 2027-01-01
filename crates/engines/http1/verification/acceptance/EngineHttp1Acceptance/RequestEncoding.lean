import Millis
import EngineHttp1Acceptance.Fixture
import Http1BridgeEncoderState
import Http1BridgeEncoderHead
import Http1BridgeEncoderField
import Http1BridgeStartLineSpec
import Http1BridgeUriHost3
import Http1Engine.Effect.Fields.Part

/-! A concrete client request with an extension method and one Host field. -/

open Aeneas Aeneas.Std Result fictionet_engine_http1
open fictionet_proto_http1 fictionet_core.byte_stream.octets

open Http1EngineAcceptance Http1OverPipeAcceptance

namespace Http1RequestFixture

abbrev E := Http1 (Slice U8) Unit Unit NoClock 1024#usize 270#usize 1#usize 6#usize 6#usize

def requestBytes : Slice U8 :=
  Slice.from ([71#u8, 71#u8, 47#u8, 104#u8, 116#u8, 116#u8, 112#u8, 58#u8, 47#u8,
    47#u8, 104#u8, 47#u8, 72#u8, 111#u8, 115#u8, 116#u8, 104#u8]) (by scalar_tac)

def headApi : fields.Head Unit where
  octets := fun _ => ok requestBytes
  fields := fun _ => ok 1#usize
  field := fun _ i => ok (if i = 0#usize then some ⟨⟨12#usize, 16#usize⟩, ⟨16#usize, 17#usize⟩⟩ else none)

def room : Slice U8 := Slice.from (List.replicate 32 0#u8) (by simp; scalar_tac)

def request : Command (Slice U8) Unit :=
  .Request () ⟨⟨3#usize, 12#usize⟩, false, false, false⟩
    ⟨0#usize, 2#usize⟩ ⟨2#usize, 3#usize⟩ http1.start.Version.HTTP_11 room .None false

def take (s : E) := Http1.take_above sliceRef sliceMut sliceClone headApi kKU fixtureClock s
def give (s : E) := Http1.give_below sliceRef sliceMut sliceClone headApi kKU fixtureClock s

theorem fits_client : Http1.fits 1024#usize 270#usize 1#usize 6#usize 6#usize
      sliceRef sliceMut sliceClone headApi kKU fixtureClock cfg false = ok true :=
  fits_with_buffers sliceRef sliceMut sliceClone headApi false

structure FreshClient (s : E) : Prop where
  server : s.server = false
  config : s.config = cfg
  read : s.read = .Head
  write : s.write = .Ready
  live : s.connection.live = true
  front : s.front = none
  idle : s.encoder.state = .Idle
  limits : s.encoder.limits = cfg.decoder.limits

theorem client_fresh :
    ∃ s : E, Http1.new 1024#usize 270#usize 1#usize 6#usize 6#usize
      sliceRef sliceMut sliceClone headApi kKU fixtureClock ⟨0#u64⟩ cfg false () () = ok (some s) ∧ FreshClient s := by
  obtain ⟨d, hd⟩ := client_ok
  obtain ⟨e, he, facts⟩ := Http1Bridge.Encoder.new_spec (LINES := 270#usize) kKU () cfg.decoder.limits
  obtain ⟨t, ht⟩ := table_new_ok U64 (Exchange Unit) 1#usize
  obtain ⟨q, hq⟩ := queue_new_ok (Wire (Slice U8)) 6#usize
  obtain ⟨u, hu⟩ := queue_new_ok (Event (Slice U8)) 6#usize
  unfold Http1.new
  rw [fits_client]
  simp only [bind_ok, Bool.false_eq_true, ↓reduceIte, hd, he, ht, hq, hu, connection.Rules.new,
    Machines.as_micros_eq]
  refine ⟨_, rfl, ?_⟩
  exact {
    server := rfl
    config := rfl
    read := rfl
    write := rfl
    live := rfl
    front := rfl
    idle := facts.2.2.1
    limits := facts.2.1 }

def methodView : Slice U8 := Slice.from [71#u8, 71#u8] (by scalar_tac)
def targetView : Slice U8 := Slice.from [47#u8] (by scalar_tac)
def uriView : Slice U8 :=
  Slice.from [104#u8, 116#u8, 116#u8, 112#u8, 58#u8, 47#u8, 47#u8, 104#u8, 47#u8] (by scalar_tac)
def nameView : Slice U8 := Slice.from [72#u8, 111#u8, 115#u8, 116#u8] (by scalar_tac)
def valueView : Slice U8 := Slice.from [104#u8] (by scalar_tac)

private theorem part_eq (a b : Usize) (view : Slice U8) (ab : a.val ≤ b.val)
    (fits : b.val ≤ requestBytes.val.length)
    (eq : view.val = (requestBytes.val.take b.val).drop a.val) :
    fields.part requestBytes a b = ok view := by
  obtain ⟨actual, run, values⟩ := Http1EngineRuns.part_spec requestBytes a b ab fits
  rw [run, Slice.ext actual view (values.trans eq.symm)]

theorem method_read : fields.part requestBytes 0#usize 2#usize = ok methodView :=
  part_eq _ _ _ (by simp) (by decide +kernel) (by decide +kernel)
theorem target_read : fields.part requestBytes 2#usize 3#usize = ok targetView :=
  part_eq _ _ _ (by simp) (by decide +kernel) (by decide +kernel)
theorem uri_read : fields.part requestBytes 3#usize 12#usize = ok uriView :=
  part_eq _ _ _ (by simp) (by decide +kernel) (by decide +kernel)
theorem name_read : fields.part requestBytes 12#usize 16#usize = ok nameView :=
  part_eq _ _ _ (by simp) (by decide +kernel) (by decide +kernel)
theorem value_read : fields.part requestBytes 16#usize 17#usize = ok valueView :=
  part_eq _ _ _ (by simp) (by decide +kernel) (by decide +kernel)

theorem facts_read : fields.facts_of headApi () = ok fields.Facts.NONE := by
  unfold fields.facts_of
  have octets : headApi.octets () = ok requestBytes := rfl
  have count : headApi.fields () = ok 1#usize := rfl
  simp only [octets, count, bind_ok]
  rw [fields.facts_of_loop.eq_def]
  simp only [show (0#usize : Usize) < 1#usize by simp, ↓reduceIte]
  have field : headApi.field () 0#usize =
      ok (some ⟨⟨12#usize, 16#usize⟩, ⟨16#usize, 17#usize⟩⟩) := by
    simp [headApi]
  simp only [field, bind_ok, name_read, value_read, usize_add_eq 0#usize 1#usize 1#usize (by simp)]
  have ordinary : fields.line fields.Facts.NONE nameView valueView = ok fields.Facts.NONE := by
    unfold fields.line fields.same
    simp [nameView, Array.to_slice, Slice.len, lift, Usize.ofNatCore]
  rw [ordinary, bind_ok, fields.facts_of_loop.eq_def]
  simp


def padded (written : List U8) : Slice U8 :=
  Slice.from (written.take 32 ++ List.replicate (32 - written.length) 0#u8) (by
    rw [List.length_append, List.length_take, List.length_replicate]
    scalar_tac)

theorem write_exact (out bytes result : Slice U8) (at_ end_ : Usize)
    (fits : at_.val + bytes.val.length ≤ out.val.length)
    (stop : end_.val = at_.val + bytes.val.length)
    (body : result.val = Http1Bridge.overwrite out.val at_.val bytes.val) :
    http1.encoder.write out at_ bytes = ok (some end_, result) := by
  obtain ⟨next, output, run, stop', body'⟩ := Http1Bridge.Encoder.write_fit out at_ bytes fits
  rw [run, UScalar.eq_of_val_eq (stop'.trans stop.symm), Slice.ext output result (body'.trans body.symm)]

private def space : Slice U8 := Array.to_slice (Array.make 1#usize [32#u8])
def crlf : Slice U8 := Array.to_slice (Array.make 2#usize [13#u8, 10#u8])
private def wireVersion : Slice U8 :=
  Slice.from [72#u8, 84#u8, 84#u8, 80#u8, 47#u8, 49#u8, 46#u8, 49#u8] (by scalar_tac)

def firstLine : List U8 :=
  methodView.val ++ space.val ++ targetView.val ++ space.val ++ wireVersion.val

structure WrittenLine {LINES : Usize} (before after : http1.encoder.Encoder Unit LINES) : Prop where
  state : after.state = .Head
  count : after.count.val = 0
  filled : after.filled.val = 15
  limits : after.limits = before.limits
  asked : after.request = true
  connect : after.connect = false
  version : after.version = http1.start.Version.HTTP_11
  start : after.start_end = core.num.Usize.wrapping_sub 15#usize 2#usize
  line : ∃ l, after.line = some l ∧
    Http1Bridge.ofRequestLine l = Http1Bridge.requestLineM (Http1ChunkLine.specBytes firstLine) true

theorem request_line_written {LINES : Usize} (e : http1.encoder.Encoder Unit LINES)
    (idle : e.state = .Idle) :
    ∃ next, http1.encoder.Encoder.request_line kKU e room methodView targetView
        http1.start.Version.HTTP_11 = ok (.Ok (), next, padded (firstLine ++ crlf.val)) ∧ WrittenLine e next := by
  have first := write_exact room methodView (padded methodView.val) 0#usize 2#usize
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have sp1 := write_exact (padded methodView.val) space (padded (methodView.val ++ space.val)) 2#usize 3#usize
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have target := write_exact (padded (methodView.val ++ space.val)) targetView
      (padded (methodView.val ++ space.val ++ targetView.val)) 3#usize 4#usize
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have sp2 := write_exact (padded (methodView.val ++ space.val ++ targetView.val)) space
      (padded (methodView.val ++ space.val ++ targetView.val ++ space.val)) 4#usize 5#usize
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have version := write_exact (padded (methodView.val ++ space.val ++ targetView.val ++ space.val))
      wireVersion (padded firstLine) 5#usize 13#usize
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have endLine := write_exact (padded firstLine) crlf (padded (firstLine ++ crlf.val)) 13#usize 15#usize
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  unfold http1.encoder.Encoder.request_line
  have sendable : http1.encoder.sendable http1.start.Version.HTTP_11 = ok true := by
    rw [Http1Bridge.Encoder.sendable_spec, Http1Bridge.version_HTTP_11_eq]
    congr 1
  have versionArray : http1.encoder.version_octets http1.start.Version.HTTP_11 =
      ok (Array.make 8#usize [72#u8, 84#u8, 84#u8, 80#u8, 47#u8, 49#u8, 46#u8, 49#u8]) := by
    rw [Http1Bridge.version_HTTP_11_eq]
    unfold http1.encoder.version_octets
    have digit : core.num.U8.wrapping_add 48#u8 1#u8 = 49#u8 := by
      apply UScalar.eq_of_val_eq
      change (48 + 1) % 256 = 49
      decide
    simp only [digit, lift, bind_ok]
  have asVersion : Array.to_slice (Array.make 8#usize [72#u8, 84#u8, 84#u8, 80#u8, 47#u8, 49#u8, 46#u8, 49#u8]) =
      wireVersion := rfl
  have spaceEq : (Array.make 1#usize [32#u8]).to_slice = space := rfl
  have crlfEq : (Array.make 2#usize [13#u8, 10#u8]).to_slice = crlf := rfl
  obtain ⟨lineBytes, readPart, partData⟩ := Http1Bridge.part_spec (padded firstLine) 0#usize 13#usize
  obtain ⟨line, readLine, model⟩ := Http1Bridge.request_line_spec lineBytes true
  have data : lineBytes.val = firstLine := by rw [partData]; decide +kernel
  rw [data] at model
  have lineFields : line.valid = true ∧ line.method_end.val = 2 ∧ line.target_end.val = 4 := by
    have facts := congrArg (fun l : Http1Bridge.RLM => (l.valid, l.methodEnd, l.targetEnd)) model
    have evaluated :
        (fun l : Http1Bridge.RLM => (l.valid, l.methodEnd, l.targetEnd))
          (Http1Bridge.requestLineM (Http1ChunkLine.specBytes firstLine) true) = (true, 2, 4) := by
      decide +kernel
    simpa [Http1Bridge.ofRequestLine] using facts.trans evaluated
  have methodEnd : line.method_end = Slice.len methodView :=
    UScalar.eq_of_val_eq lineFields.2.1
  have targetEnd : line.target_end = core.num.Usize.wrapping_sub 13#usize 9#usize := by
    apply UScalar.eq_of_val_eq
    rw [lineFields.2.2]
    simp only [core.num.Usize.wrapping_sub_val_eq, UScalar.ofNatCore_val_eq]
    have size : 9 < UScalar.size .Usize := by
      exact UScalar.hSize (9#usize : Usize)
    have add : 13 + (UScalar.size .Usize - 9) = 4 + UScalar.size .Usize := by omega
    rw [add, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  simp only [List.append_assoc] at sp2 version
  simp [idle, lift, sendable, first, spaceEq, sp1, target, sp2, versionArray, asVersion, version,
    readPart, readLine, lineFields.1, methodEnd, targetEnd, crlfEq, endLine]
  have noConnect : http1.class.exact methodView
      (Array.make 7#usize [67#u8, 79#u8, 78#u8, 78#u8, 69#u8, 67#u8, 84#u8]).to_slice = ok false := by
    rw [Http1Bridge.exact_spec]
    rfl
  rw [noConnect, bind_ok]
  refine ⟨_, rfl, ?_⟩
  exact {
    state := rfl
    count := rfl
    filled := rfl
    limits := rfl
    asked := rfl
    connect := rfl
    version := rfl
    start := rfl
    line := ⟨line, rfl, model⟩ }

private def hostLine : List U8 := nameView.val ++ [58#u8, 32#u8] ++ valueView.val
def headWithoutEmptyLine : List U8 := firstLine ++ crlf.val ++ hostLine ++ crlf.val

def hostRow : http1.lines.Row :=
  { http1.lines.Row.EMPTY with
    start := UScalar.cast .U32 15#usize
    «end» := UScalar.cast .U32 22#usize
    name_end := UScalar.cast .U32 (core.num.Usize.wrapping_add 15#usize (Slice.len nameView))
    value_start := UScalar.cast .U32 (core.num.Usize.wrapping_sub 22#usize (Slice.len valueView))
    value_end := UScalar.cast .U32 22#usize
    clean := true
    known := Http1Bridge.Field.knownRef (Http1Bridge.sb nameView) }

structure WrittenHost (original next : http1.encoder.Encoder Unit 270#usize) : Prop where
  count : next.count.val = 1
  filled : next.filled.val = 24
  state : next.state = .Head
  limits : next.limits = original.limits
  row : next.rows.list.val[0]? = some hostRow
  start : next.start_end = original.start_end
  asked : next.request = true
  connect : next.connect = false
  version : next.version = http1.start.Version.HTTP_11
  storedLine : ∃ line, next.line = some line ∧
    Http1Bridge.ofRequestLine line = Http1Bridge.requestLineM (Http1ChunkLine.specBytes firstLine) true

theorem host_written {original enc : http1.encoder.Encoder Unit 270#usize}
    (line : WrittenLine original enc) (limits : enc.limits = cfg.decoder.limits) :
    ∃ next, http1.encoder.Encoder.field kKU enc (padded (firstLine ++ crlf.val)) nameView valueView =
      ok (.Ok (), next, padded headWithoutEmptyLine) ∧ WrittenHost enc next := by
  obtain ⟨lineBytes, refused, next, remaining⟩ :=
    Http1Bridge.Encoder.field_spec kKU enc false (.inl ⟨line.state, rfl⟩)
      (padded (firstLine ++ crlf.val)) nameView valueView
  obtain ⟨output, run, lineData, guarantees⟩ := remaining
  have data : lineBytes = hostLine := lineData
  have valid : Http1Bridge.Encoder.fieldOk false ⟨Http1Bridge.sb nameView, Http1Bridge.sb valueView⟩ = true := by
    decide +kernel
  have spare : enc.count.val < (270#usize : Usize).val := by rw [line.count]; decide +kernel
  have outputRoom : enc.filled.val + lineBytes.length + 2 ≤ (padded (firstLine ++ crlf.val)).val.length := by
    rw [data, line.filled]
    decide +kernel
  have endSmall : enc.filled.val + lineBytes.length + 2 ≤ 4294967295 := by
    rw [data, line.filled]
    decide +kernel
  have lineRoom : lineBytes.length ≤ enc.limits.max_field_line.val := by
    rw [data, limits]
    decide +kernel
  have okWrite := guarantees.2.2.2.2.2.2.2 valid spare outputRoom endSmall (fun h => nomatch h) (fun _ => lineRoom)
  obtain ⟨stop, written, rows, shape⟩ := okWrite
  obtain ⟨stopValue, writtenValue, rfl, after⟩ := shape
  obtain ⟨outBytes, rowData, after⟩ := after
  rw [data, line.filled] at outBytes stopValue
  have outEq : output = padded headWithoutEmptyLine := by
    apply Slice.ext
    rw [outBytes]
    decide +kernel
  subst output
  refine ⟨next, run, ?_⟩
  rw [after]
  exact {
    count := by
      change (core.num.Usize.wrapping_add enc.count 1#usize).val = 1
      simp only [core.num.Usize.wrapping_add_val_eq, line.count, UScalar.ofNatCore_val_eq, Nat.zero_add]
      rw [Nat.mod_eq_of_lt]
      exact UScalar.hSize (1#usize : Usize)
    filled := by
      change written.val = 24
      have length : hostLine.length = 7 := by decide +kernel
      omega
    state := line.state
    limits := rfl
    row := by
      rw [rowData, line.count, Http1BridgeLines.putList_last]
      have fieldStart : enc.filled = 15#usize := UScalar.eq_of_val_eq line.filled
      have fieldStop : stop = 22#usize :=
        UScalar.eq_of_val_eq (stopValue.trans (by with_unfolding_all rfl))
      rw [fieldStart, fieldStop, hostRow]
    start := rfl
    asked := line.asked
    connect := line.connect
    version := line.version
    storedLine := line.line }


structure ReadAuthority (u : http1.uri.Absolute) : Prop where
  schemeEnd : u.scheme_end = 4#usize
  authority : u.has_authority = true
  userinfo : u.authority.userinfo = false
  hostStart : u.authority.host_start = 7#usize
  hostEnd : u.authority.host_end = 8#usize
  authorityEnd : u.authority.end = 8#usize
  uriEnd : u.end = 9#usize

theorem uri_absolute :
    ∃ u, http1.uri.absolute_form uriView 0#usize = ok (some u) ∧ ReadAuthority u := by
  obtain ⟨parsed, run, model⟩ := Http1Bridge.absolute_form_spec uriView 0#usize
  have concrete :
      (Http1Bridge.absoluteM (Http1Bridge.sbFrom uriView 0#usize)).map (fun q =>
        ((0#usize : Usize).val + q.1, q.2.1,
          (q.2.2.1.1, (0#usize : Usize).val + q.2.2.1.2.1,
            (0#usize : Usize).val + q.2.2.1.2.2.1, (0#usize : Usize).val + q.2.2.1.2.2.2),
          (0#usize : Usize).val + q.2.2.2)) =
        some (4, true, (false, 7, 8, 8), 9) := by with_unfolding_all rfl
  rw [concrete] at model
  cases parsed with
  | none => simp at model
  | some u =>
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at model
    exact ⟨u, run, {
      schemeEnd := UScalar.eq_of_val_eq model.1
      authority := model.2.1
      userinfo := model.2.2.1.1
      hostStart := UScalar.eq_of_val_eq model.2.2.1.2.1
      hostEnd := UScalar.eq_of_val_eq model.2.2.1.2.2.1
      authorityEnd := UScalar.eq_of_val_eq model.2.2.1.2.2.2
      uriEnd := UScalar.eq_of_val_eq model.2.2.2 }⟩

private theorem uri_part_exact (a b : Usize) (view : Slice U8) (ab : a.val ≤ b.val)
    (fits : b.val ≤ uriView.val.length)
    (eq : view.val = (uriView.val.take b.val).drop a.val) :
    http1.class.part uriView a b = ok view := by
  obtain ⟨actual, run, values⟩ := Http1Bridge.part_spec uriView a b
  have same : actual.val = view.val := by
    rw [values, eq]
    simp [Http1Bridge.range, ab, fits]
  rw [run, Slice.ext actual view same]

theorem uri_host : http1.class.part uriView 7#usize 8#usize = ok valueView :=
  uri_part_exact _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem uri_path : http1.class.part uriView 8#usize 9#usize = ok targetView :=
  uri_part_exact _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)


def clientSendContext : http1.send.ClientSendCtx where
  target_uri := uriView
  peer_is_11 := true
  to_proxy := false
  server_wide := false
  persistent := true
  waits_for_100 := false
  server_rejected_higher_version := false

end Http1RequestFixture
