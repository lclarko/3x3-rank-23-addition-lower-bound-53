module
public import Mission53.Compact.Direct0000
public import Mission53.Compact.Direct0001
public import Mission53.Compact.Direct0002
public import Mission53.Compact.Direct0003
public import Mission53.Compact.Direct0004
public import Mission53.Compact.Direct0005
public import Mission53.Compact.Direct0006
public import Mission53.Compact.Direct0007
public import Mission53.Compact.Direct0008
public import Mission53.Compact.Direct0009
public import Mission53.Compact.Direct0010
public import Mission53.Compact.Direct0011
public import Mission53.Compact.Direct0012
public import Mission53.Compact.Direct0013
public import Mission53.Compact.Direct0014
public import Mission53.Compact.Direct0015
public import Mission53.Compact.Direct0016
public import Mission53.Compact.Direct0017
public import Mission53.Compact.Direct0018
public import Mission53.Compact.Direct0019
public import Mission53.Compact.Direct0020
public import Mission53.Compact.Direct0021
public import Mission53.Compact.Direct0022
public import Mission53.Compact.Direct0023
public import Mission53.Compact.Direct0024
public import Mission53.Compact.Direct0025
public import Mission53.Compact.Direct0026
public import Mission53.Compact.Direct0027
public import Mission53.Compact.Direct0028
public import Mission53.Compact.Direct0029
public import Mission53.Compact.Direct0030
public import Mission53.Compact.Direct0031
public import Mission53.Compact.Direct0032
public import Mission53.Compact.Direct0033
public import Mission53.Compact.Direct0034
public import Mission53.Compact.Direct0035
public import Mission53.Compact.Direct0036
public import Mission53.Compact.Direct0037
public import Mission53.Compact.Direct0038
public import Mission53.Compact.Direct0039
public import Mission53.Compact.Direct0040
public import Mission53.Compact.Direct0041
public import Mission53.Compact.Direct0042
public import Mission53.Compact.Direct0043
public import Mission53.Compact.Direct0044
public import Mission53.Compact.Direct0045
public import Mission53.Compact.Direct0046
public import Mission53.Compact.Direct0047
public import Mission53.Compact.Direct0048
public import Mission53.Compact.Direct0049
public import Mission53.Compact.Direct0050
public import Mission53.Compact.Direct0051
public import Mission53.Compact.Direct0052
public import Mission53.Compact.Direct0053
public import Mission53.Compact.Direct0054
public import Mission53.Compact.Direct0055
public import Mission53.Compact.Direct0056
public import Mission53.Compact.Direct0057
public import Mission53.Compact.Direct0058
public import Mission53.Compact.Direct0059
public import Mission53.Compact.Direct0060
public import Mission53.Compact.Direct0061
public import Mission53.Compact.Direct0062
public import Mission53.Compact.Direct0063
public import Mission53.Compact.Direct0064
public import Mission53.Compact.Direct0065
public import Mission53.Compact.Direct0066
public import Mission53.Compact.Direct0067
public import Mission53.Compact.Direct0068
public import Mission53.Compact.Direct0069
public import Mission53.Compact.Direct0070
public import Mission53.Compact.Direct0071
public import Mission53.Compact.Direct0072
public import Mission53.Compact.Direct0073
public import Mission53.Compact.Direct0074
public import Mission53.Compact.Direct0075
public import Mission53.Compact.Direct0076
public import Mission53.Compact.Direct0077
public import Mission53.Compact.Direct0078
public import Mission53.Compact.Direct0079
public import Mission53.Compact.Direct0080
public import Mission53.Compact.Direct0081
public import Mission53.Compact.Direct0082
public import Mission53.Compact.Direct0083
public import Mission53.Compact.Direct0084
public import Mission53.Compact.Direct0085
public import Mission53.Compact.Direct0086
public import Mission53.Compact.Direct0087
public import Mission53.Compact.Direct0088
public import Mission53.Compact.Direct0089
public import Mission53.Compact.Direct0090
public import Mission53.Compact.Direct0091
public import Mission53.Compact.Direct0092
public import Mission53.Compact.Direct0093
public import Mission53.Compact.Direct0094
public import Mission53.Compact.Direct0095
public import Mission53.Compact.Direct0096
public import Mission53.Compact.Direct0097
public import Mission53.Compact.Direct0098
public import Mission53.Compact.Direct0099
public import Mission53.Compact.Direct0100
public import Mission53.Compact.Direct0101
public import Mission53.Compact.Direct0102
public import Mission53.Compact.Direct0103
public import Mission53.Compact.Direct0104
public import Mission53.Compact.Direct0105
public import Mission53.Compact.Direct0106
public import Mission53.Compact.Direct0107
public import Mission53.Compact.Direct0108
public import Mission53.Compact.Direct0109
public import Mission53.Compact.Direct0110
public import Mission53.Compact.Direct0111
public import Mission53.Compact.Direct0112
public import Mission53.Compact.Direct0113
public import Mission53.Compact.Direct0114
public import Mission53.Compact.Direct0115
public import Mission53.Compact.Direct0116
public import Mission53.Compact.Direct0117
public import Mission53.Compact.Direct0118
public import Mission53.Compact.Direct0119
/-! An explicit checked set of terminal one-sided obstructions. -/
@[expose] public section
namespace Mission53.Compact
set_option maxRecDepth 15000
set_option maxHeartbeats 40000000
def Direct : List (List Nat) := [Direct0000, Direct0001, Direct0002, Direct0003, Direct0004, Direct0005, Direct0006, Direct0007, Direct0008, Direct0009, Direct0010, Direct0011, Direct0012, Direct0013, Direct0014, Direct0015, Direct0016, Direct0017, Direct0018, Direct0019, Direct0020, Direct0021, Direct0022, Direct0023, Direct0024, Direct0025, Direct0026, Direct0027, Direct0028, Direct0029, Direct0030, Direct0031, Direct0032, Direct0033, Direct0034, Direct0035, Direct0036, Direct0037, Direct0038, Direct0039, Direct0040, Direct0041, Direct0042, Direct0043, Direct0044, Direct0045, Direct0046, Direct0047, Direct0048, Direct0049, Direct0050, Direct0051, Direct0052, Direct0053, Direct0054, Direct0055, Direct0056, Direct0057, Direct0058, Direct0059, Direct0060, Direct0061, Direct0062, Direct0063, Direct0064, Direct0065, Direct0066, Direct0067, Direct0068, Direct0069, Direct0070, Direct0071, Direct0072, Direct0073, Direct0074, Direct0075, Direct0076, Direct0077, Direct0078, Direct0079, Direct0080, Direct0081, Direct0082, Direct0083, Direct0084, Direct0085, Direct0086, Direct0087, Direct0088, Direct0089, Direct0090, Direct0091, Direct0092, Direct0093, Direct0094, Direct0095, Direct0096, Direct0097, Direct0098, Direct0099, Direct0100, Direct0101, Direct0102, Direct0103, Direct0104, Direct0105, Direct0106, Direct0107, Direct0108, Direct0109, Direct0110, Direct0111, Direct0112, Direct0113, Direct0114, Direct0115, Direct0116, Direct0117, Direct0118, Direct0119]
theorem Direct_ok : Checked Direct := by
  simp only [Checked, Direct, List.all_cons, List.all_nil, Direct0000_ok, Direct0001_ok, Direct0002_ok, Direct0003_ok, Direct0004_ok, Direct0005_ok, Direct0006_ok, Direct0007_ok, Direct0008_ok, Direct0009_ok, Direct0010_ok, Direct0011_ok, Direct0012_ok, Direct0013_ok, Direct0014_ok, Direct0015_ok, Direct0016_ok, Direct0017_ok, Direct0018_ok, Direct0019_ok, Direct0020_ok, Direct0021_ok, Direct0022_ok, Direct0023_ok, Direct0024_ok, Direct0025_ok, Direct0026_ok, Direct0027_ok, Direct0028_ok, Direct0029_ok, Direct0030_ok, Direct0031_ok, Direct0032_ok, Direct0033_ok, Direct0034_ok, Direct0035_ok, Direct0036_ok, Direct0037_ok, Direct0038_ok, Direct0039_ok, Direct0040_ok, Direct0041_ok, Direct0042_ok, Direct0043_ok, Direct0044_ok, Direct0045_ok, Direct0046_ok, Direct0047_ok, Direct0048_ok, Direct0049_ok, Direct0050_ok, Direct0051_ok, Direct0052_ok, Direct0053_ok, Direct0054_ok, Direct0055_ok, Direct0056_ok, Direct0057_ok, Direct0058_ok, Direct0059_ok, Direct0060_ok, Direct0061_ok, Direct0062_ok, Direct0063_ok, Direct0064_ok, Direct0065_ok, Direct0066_ok, Direct0067_ok, Direct0068_ok, Direct0069_ok, Direct0070_ok, Direct0071_ok, Direct0072_ok, Direct0073_ok, Direct0074_ok, Direct0075_ok, Direct0076_ok, Direct0077_ok, Direct0078_ok, Direct0079_ok, Direct0080_ok, Direct0081_ok, Direct0082_ok, Direct0083_ok, Direct0084_ok, Direct0085_ok, Direct0086_ok, Direct0087_ok, Direct0088_ok, Direct0089_ok, Direct0090_ok, Direct0091_ok, Direct0092_ok, Direct0093_ok, Direct0094_ok, Direct0095_ok, Direct0096_ok, Direct0097_ok, Direct0098_ok, Direct0099_ok, Direct0100_ok, Direct0101_ok, Direct0102_ok, Direct0103_ok, Direct0104_ok, Direct0105_ok, Direct0106_ok, Direct0107_ok, Direct0108_ok, Direct0109_ok, Direct0110_ok, Direct0111_ok, Direct0112_ok, Direct0113_ok, Direct0114_ok, Direct0115_ok, Direct0116_ok, Direct0117_ok, Direct0118_ok, Direct0119_ok]
  <;> rfl

theorem Direct_len : Direct.flatten.length = 30594 := by
  simp only [Direct, List.flatten_cons, List.flatten_nil, List.length_append, List.length_nil,
    Direct0000_len, Direct0001_len, Direct0002_len, Direct0003_len, Direct0004_len, Direct0005_len, Direct0006_len, Direct0007_len, Direct0008_len, Direct0009_len, Direct0010_len, Direct0011_len, Direct0012_len, Direct0013_len, Direct0014_len, Direct0015_len, Direct0016_len, Direct0017_len, Direct0018_len, Direct0019_len, Direct0020_len, Direct0021_len, Direct0022_len, Direct0023_len, Direct0024_len, Direct0025_len, Direct0026_len, Direct0027_len, Direct0028_len, Direct0029_len, Direct0030_len, Direct0031_len, Direct0032_len, Direct0033_len, Direct0034_len, Direct0035_len, Direct0036_len, Direct0037_len, Direct0038_len, Direct0039_len, Direct0040_len, Direct0041_len, Direct0042_len, Direct0043_len, Direct0044_len, Direct0045_len, Direct0046_len, Direct0047_len, Direct0048_len, Direct0049_len, Direct0050_len, Direct0051_len, Direct0052_len, Direct0053_len, Direct0054_len, Direct0055_len, Direct0056_len, Direct0057_len, Direct0058_len, Direct0059_len, Direct0060_len, Direct0061_len, Direct0062_len, Direct0063_len, Direct0064_len, Direct0065_len, Direct0066_len, Direct0067_len, Direct0068_len, Direct0069_len, Direct0070_len, Direct0071_len, Direct0072_len, Direct0073_len, Direct0074_len, Direct0075_len, Direct0076_len, Direct0077_len, Direct0078_len, Direct0079_len, Direct0080_len, Direct0081_len, Direct0082_len, Direct0083_len, Direct0084_len, Direct0085_len, Direct0086_len, Direct0087_len, Direct0088_len, Direct0089_len, Direct0090_len, Direct0091_len, Direct0092_len, Direct0093_len, Direct0094_len, Direct0095_len, Direct0096_len, Direct0097_len, Direct0098_len, Direct0099_len, Direct0100_len, Direct0101_len, Direct0102_len, Direct0103_len, Direct0104_len, Direct0105_len, Direct0106_len, Direct0107_len, Direct0108_len, Direct0109_len, Direct0110_len, Direct0111_len, Direct0112_len, Direct0113_len, Direct0114_len, Direct0115_len, Direct0116_len, Direct0117_len, Direct0118_len, Direct0119_len]

end Mission53.Compact
