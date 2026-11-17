import Http1EngineSpec
import FictionetEngineHttp1.Groups.Error
import FictionetProtoHttp1.Groups.http1_head_FramingError
import FictionetProtoHttp1.Groups.http1_head_BodyKind

namespace Http1EngineProofs

def error : fictionet_engine_http1.Error → HttpSpec.Error
  | .Malformed => .malformed
  | .BadHost => .badHost
  | .BadTargetPort => .badTargetPort
  | .InvalidLength => .invalidLength
  | .NonfinalChunked => .nonfinalChunked
  | .BothFraming => .bothFraming
  | .RepeatedLength => .repeatedLength
  | .CodingParameters => .codingParameters
  | .UnknownCoding => .unknownCoding
  | .MethodTooLong => .methodTooLong
  | .TargetTooLong => .targetTooLong
  | .FieldsTooLarge => .fieldsTooLarge
  | .ContentTooLarge => .contentTooLarge
  | .BrokenChunked => .brokenChunked
  | .UnsupportedVersion => .unsupportedVersion
  | .Incomplete => .incomplete
  | .InvalidSwitch => .invalidSwitch

def framingError : fictionet_proto_http1.http1.head.FramingError → Http1Spec.FramingError
  | .TeNotChunkedFinal => .teNotChunkedFinal
  | .InvalidContentLength => .invalidContentLength
  | .BothClTe => .bothClTe
  | .RepeatedCl => .repeatedClRejected
  | .InvalidTransferEncoding => .invalidTransferEncoding

def requestError : fictionet_proto_http1.http1.head.RequestError → Http1Spec.RequestError
  | .WsBeforeColon => .wsBeforeColon
  | .ObsFold => .obsFold
  | .Host => .host
  | .TargetTooLong => .targetTooLong
  | .HeaderTooLarge => .headerTooLarge
  | .TrailerTooLarge => .trailerTooLarge
  | .MethodTooLong => .methodTooLong
  | .ConnectPort => .connectPort
  | .HttpEmptyHost => .httpEmptyHost
  | .Userinfo => .userinfo
  | .Framing e => .framing (framingError e)
  | .UnknownCoding => .unknownCoding
  | .ChunkedParams => .chunkedParams
  | .CompressionParams => .compressionParams
  | .BadChunked => .badChunked
  | .BadRequestLine => .badRequestLine
  | .VersionNotSupported => .versionNotSupported
  | .ContentTooLarge => .contentTooLarge
  | .Malformed => .malformed

end Http1EngineProofs
