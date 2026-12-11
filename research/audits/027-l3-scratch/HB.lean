import N13Cert.FrameData
open N101213Core N13Cert
set_option maxHeartbeats 1000 in
theorem hb_F4_1000 : Z13_4.check = true := by decide +kernel
